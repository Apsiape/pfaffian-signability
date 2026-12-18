import Pfaffian.Certificate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Proposition 9: finding a signing with an oracle

The oracle of the paper answers NP questions ("is there a common basis whose signed product
differs from that of `T₀`?") and the witness is recovered "by fixing one membership bit at a
time".  We model:

* a *search oracle* `O s`: `none` if every common basis has the same `s`-signed product as
  `T₀`, otherwise some common basis with a different signed product (`SearchSpec`);
* the bitwise recovery of a witness from a *decision oracle* (`recover`, `recover_spec`), which
  uses exactly `|E|` decision queries.

`searchLoop` is the loop in Section 7.  `searchLoop_correct`: with fuel `|E| + 1` it
returns a correct answer (a signing making the pair Pfaffian, or `none` only if no signing
exists) after at most `|E| + 1` search-oracle calls; the invariant is that the appended
equations are independent, so their number never exceeds `|E|` ("at most `|E|` rank
increases").
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

variable {K : Type*} [Field K] {m E : Type*} [Fintype m] [DecidableEq m] [Fintype E]
  [DecidableEq E]

/-- Outcome of the search. -/
inductive SearchResult (E K : Type*)
  | signing (ε : E → K)
  | noSigning

/-- The specification of the search oracle relative to a common basis `T₀`. -/
def SearchSpec (A P : Matrix m E K) (T₀ : Finset E) (O : (E → ZMod 2) → Option (Finset E)) :
    Prop :=
  ∀ s : E → ZMod 2,
    (O s = none → ∀ T, IsCommonBasis A P T →
      d (signCols A (signOf s)) P T = d (signCols A (signOf s)) P T₀) ∧
    (∀ T, O s = some T → IsCommonBasis A P T ∧
      d (signCols A (signOf s)) P T ≠ d (signCols A (signOf s)) P T₀)

/-- The augmented row of equation (1) for `T`. -/
noncomputable def eqRow (A P : Matrix m E K) (T₀ T : Finset E) : (E → ZMod 2) × ZMod 2 :=
  (rowVec T₀ T, rhs A P T₀ T)

open Classical in
/-- The loop in Section 7; returns the result and the number of search-oracle calls. -/
noncomputable def searchLoop (A P : Matrix m E K) (T₀ : Finset E)
    (O : (E → ZMod 2) → Option (Finset E)) :
    ℕ → List ((E → ZMod 2) × ZMod 2) → SearchResult E K × ℕ
  | 0, _ => (.noSigning, 0)
  | fuel + 1, eqs =>
    if h : Consistent {w | w ∈ eqs} then
      match O (Classical.choose h) with
      | none => (.signing (signOf (Classical.choose h)), 1)
      | some T =>
        if d A P T = d A P T₀ ∨ d A P T = -d A P T₀ then
          let r := searchLoop A P T₀ O fuel (eqs ++ [eqRow A P T₀ T])
          (r.1, r.2 + 1)
        else (.noSigning, 1)
    else (.noSigning, 0)

/-- Correctness of an outcome. -/
def Correct (A P : Matrix m E K) : SearchResult E K → Prop
  | .signing ε => IsSigning ε ∧ IsPfaffian (signCols A ε) P
  | .noSigning => ¬ IsSignable A P

/-- Valid rows: equations (1) of common bases with equal magnitudes. -/
def ValidRow (A P : Matrix m E K) (T₀ : Finset E) (w : (E → ZMod 2) × ZMod 2) : Prop :=
  ∃ T, IsCommonBasis A P T ∧ (d A P T = d A P T₀ ∨ d A P T = -d A P T₀) ∧ w = eqRow A P T₀ T

theorem finrank_span_valid_le {A P : Matrix m E K} {T₀ : Finset E} (hT₀ : IsCommonBasis A P T₀)
    (S : Set ((E → ZMod 2) × ZMod 2)) (hS : ∀ w ∈ S, ValidRow A P T₀ w) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) ≤ Fintype.card E := by
  rcases isEmpty_or_nonempty E with hE | hE
  · -- no columns: every valid row is zero
    have : Submodule.span (ZMod 2) S = ⊥ := by
      rw [Submodule.span_eq_bot]
      intro w hw
      obtain ⟨T, hT, -, rfl⟩ := hS w hw
      have hTT : T = T₀ := by ext e; exact isEmptyElim e
      subst hTT
      ext e
      · exact isEmptyElim e
      · simp [eqRow, rhs]
    rw [this, finrank_bot]; exact Nat.zero_le _
  · rw [← finrank_evenSubspace]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    intro w hw
    obtain ⟨T, hT, -, rfl⟩ := hS w hw
    exact sum_rowVec T₀ T (hT.1.trans hT₀.1.symm)

/-- **Loop invariant** of Proposition 9: if the current equations are valid
rows (equations (1) of common bases with equal magnitudes) and independent (their number equals
the dimension of their span, which is at most `|E|`), and the remaining fuel covers the
remaining `|E| + 1 - (number of equations)` rounds, then the loop returns a correct answer with
at most `fuel` oracle calls.  Each appended equation excludes the current solution, so it is
outside the span and the rank rises. -/
theorem searchLoop_invariant (h2 : (-1 : K) ≠ 1) {A P : Matrix m E K} {T₀ : Finset E}
    (hT₀ : IsCommonBasis A P T₀) {O : (E → ZMod 2) → Option (Finset E)}
    (hO : SearchSpec A P T₀ O) : ∀ fuel (eqs : List ((E → ZMod 2) × ZMod 2)),
      (∀ w ∈ eqs, ValidRow A P T₀ w) →
      eqs.length ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w | w ∈ eqs}) →
      Fintype.card E + 1 ≤ eqs.length + fuel →
      Correct A P (searchLoop A P T₀ O fuel eqs).1 ∧ (searchLoop A P T₀ O fuel eqs).2 ≤ fuel := by
  classical
  -- a solution of the valid rows is satisfied by every good signing
  have hvalid_sat : ∀ w, ValidRow A P T₀ w → ∀ s : E → ZMod 2,
      IsPfaffian (signCols A (signOf s)) P → w.1 ⬝ᵥ s = w.2 := by
    rintro w ⟨T, hT, hmag, rfl⟩ s hP
    have hε := isSigning_signOf (K := K) s
    rw [eqRow, ← eq_one h2 hT₀ hmag]
    exact hP T T₀ ((isCommonBasis_signCols hε T).2 hT) ((isCommonBasis_signCols hε T₀).2 hT₀)
  intro fuel
  induction fuel with
  | zero =>
    intro eqs hval hlen hfuel
    have := finrank_span_valid_le hT₀ {w | w ∈ eqs} hval
    omega
  | succ fuel ih =>
    intro eqs hval hlen hfuel
    by_cases hc : Consistent {w | w ∈ eqs}
    swap
    · -- inconsistent: no signing exists
      simp only [searchLoop, dite_eq_right hc]
      refine ⟨?_, Nat.zero_le _⟩
      rintro ⟨ε, hε, hP⟩
      apply hc
      obtain ⟨s, rfl⟩ := exists_signOf hε
      exact ⟨s, fun w hw => hvalid_sat w (hval w hw) s hP⟩
    set s := Classical.choose hc with hs_def
    have hs : ∀ w ∈ eqs, w.1 ⬝ᵥ s = w.2 := Classical.choose_spec hc
    cases hOs : O s with
    | none =>
      simp only [searchLoop, dite_eq_left hc, ← hs_def, hOs]
      refine ⟨⟨isSigning_signOf s, fun T T' hT hT' => ?_⟩, by omega⟩
      have hsg := isSigning_signOf (K := K) s
      rw [isCommonBasis_signCols hsg] at hT hT'
      rw [(hO s).1 hOs T hT, (hO s).1 hOs T' hT']
    | some T =>
      obtain ⟨hT, hne⟩ := (hO s).2 T hOs
      by_cases hmag : d A P T = d A P T₀ ∨ d A P T = -d A P T₀
      · simp only [searchLoop, dite_eq_left hc, ← hs_def, hOs, ite_eq_left hmag]
        -- the new equation excludes `s`, so the rank rises
        have hviol : ¬ (eqRow A P T₀ T).1 ⬝ᵥ s = (eqRow A P T₀ T).2 := by
          rw [eqRow, ← eq_one h2 hT₀ hmag]; exact hne
        have hnotin : eqRow A P T₀ T ∉ Submodule.span (ZMod 2) {w | w ∈ eqs} := by
          intro hmem
          have hle : Submodule.span (ZMod 2) {w | w ∈ eqs} ≤ LinearMap.ker (residual s) := by
            rw [Submodule.span_le]
            intro w hw
            simp [residual, hs w hw]
          have := hle hmem
          simp only [LinearMap.mem_ker, residual, LinearMap.coe_mk, AddHom.coe_mk,
            sub_eq_zero] at this
          exact hviol this
        have hset : {w | w ∈ eqs ++ [eqRow A P T₀ T]} = insert (eqRow A P T₀ T) {w | w ∈ eqs} := by
          ext w; simp [or_comm]
        have hlt : Submodule.span (ZMod 2) {w | w ∈ eqs} <
            Submodule.span (ZMod 2) {w | w ∈ eqs ++ [eqRow A P T₀ T]} := by
          rw [hset]
          refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun h => hnotin ?_
          rw [h]; exact Submodule.subset_span (Set.mem_insert _ _)
        have hrank := Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨hcorr, hcalls⟩ := ih (eqs ++ [eqRow A P T₀ T])
          (by
            intro w hw
            rw [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl
            · exact hval w hw
            · exact ⟨T, hT, hmag, rfl⟩)
          (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [List.length_append, List.length_singleton]; omega)
        exact ⟨hcorr, by omega⟩
      · -- unequal magnitudes: no signing exists
        simp only [searchLoop, dite_eq_left hc, ← hs_def, hOs, ite_eq_right hmag]
        refine ⟨?_, by omega⟩
        rintro ⟨ε, hε, hP⟩
        apply hmag
        have heq := hP T T₀ ((isCommonBasis_signCols hε T).2 hT)
          ((isCommonBasis_signCols hε T₀).2 hT₀)
        rw [d_signCols, d_signCols] at heq
        have hsq₀ := prod_signing_sq hε T₀
        have hsq := prod_signing_sq hε T
        set c₀ := ∏ e ∈ T₀, ε e
        set c := ∏ e ∈ T, ε e
        have hdT : d A P T = (c * c₀) * d A P T₀ := by
          linear_combination c * heq - d A P T * hsq
        have hcc : (c * c₀) * (c * c₀) = 1 := by linear_combination c * c * hsq₀ + hsq
        rcases mul_self_eq_one_iff.1 hcc with h1 | h1
        · left; rw [hdT, h1, one_mul]
        · right; rw [hdT, h1, neg_one_mul]

/-- **Proposition 9**, the loop: started with no equations and fuel `|E| + 1`,
the loop returns a correct answer, using at most `|E| + 1` search-oracle calls. -/
theorem searchLoop_correct (h2 : (-1 : K) ≠ 1) {A P : Matrix m E K} {T₀ : Finset E}
    (hT₀ : IsCommonBasis A P T₀) {O : (E → ZMod 2) → Option (Finset E)}
    (hO : SearchSpec A P T₀ O) :
    Correct A P (searchLoop A P T₀ O (Fintype.card E + 1) []).1 ∧
      (searchLoop A P T₀ O (Fintype.card E + 1) []).2 ≤ Fintype.card E + 1 :=
  searchLoop_invariant h2 hT₀ hO _ [] (by simp) (by simp) (by simp)

/-- The whole procedure of Proposition 9: first ask for a common basis `T₀` (if there is none,
the all-positive signing works), then run the loop. -/
noncomputable def findSigning (A P : Matrix m E K) (O₀ : Option (Finset E))
    (O : Finset E → (E → ZMod 2) → Option (Finset E)) : SearchResult E K × ℕ :=
  match O₀ with
  | none => (.signing fun _ => 1, 1)
  | some T₀ =>
    let r := searchLoop A P T₀ (O T₀) (Fintype.card E + 1) []
    (r.1, r.2 + 1)

/-- **Proposition 9**: with an oracle that finds a common basis (or reports that
none exists) and a search oracle for common bases with a different signed product, the
procedure constructs a signing or correctly reports that none exists, using at most `|E| + 2`
oracle calls.  Each call is an NP question whose witness is recovered by `recover` with `|E|`
further decision queries. -/
theorem findSigning_correct (h2 : (-1 : K) ≠ 1) {A P : Matrix m E K} {O₀ : Option (Finset E)}
    {O : Finset E → (E → ZMod 2) → Option (Finset E)}
    (hO₀ : (O₀ = none → ∀ T, ¬ IsCommonBasis A P T) ∧
      ∀ T₀, O₀ = some T₀ → IsCommonBasis A P T₀)
    (hO : ∀ T₀, IsCommonBasis A P T₀ → SearchSpec A P T₀ (O T₀)) :
    Correct A P (findSigning A P O₀ O).1 ∧ (findSigning A P O₀ O).2 ≤ Fintype.card E + 2 := by
  cases h : O₀ with
  | none =>
    simp only [findSigning]
    refine ⟨⟨isSigning_one, ?_⟩, by omega⟩
    rw [signCols_one]
    intro T _ hT
    exact absurd hT (hO₀.1 h T)
  | some T₀ =>
    have hT₀ := hO₀.2 T₀ h
    obtain ⟨h1, h2'⟩ := searchLoop_correct h2 hT₀ (hO T₀ hT₀)
    simp only [findSigning]
    exact ⟨h1, by omega⟩

/-- Conversely, a correct outcome decides signability. -/
theorem Correct.isSignable_iff {A P : Matrix m E K} {r : SearchResult E K} (h : Correct A P r) :
    IsSignable A P ↔ ∃ ε, r = .signing ε := by
  cases r with
  | signing ε => exact ⟨fun _ => ⟨ε, rfl⟩, fun _ => ⟨ε, h.1, h.2⟩⟩
  | noSigning => exact ⟨fun hs => absurd hs h, fun ⟨_, hε⟩ => by cases hε⟩

/-! ### Recovering a witness bit by bit -/

/-- Fix one membership bit at a time, asking the decision oracle whether a completion exists. -/
def recover (D : Finset E → Finset E → Bool) : List E → Finset E → Finset E → Finset E
  | [], In, _ => In
  | e :: es, In, Out =>
    if D (insert e In) Out then recover D es (insert e In) Out else recover D es In (insert e Out)

/-- Bitwise recovery: with a decision oracle for "some `T` with `Q T` contains `In` and avoids
`Out`", the recovery returns such a `T`, using one query per element of `E`. -/
theorem recover_spec (Q : Finset E → Prop) (D : Finset E → Finset E → Bool)
    (hD : ∀ In Out, D In Out = true ↔ ∃ T, Q T ∧ In ⊆ T ∧ Disjoint T Out) :
    ∀ (l : List E) (In Out : Finset E), (∀ e, e ∈ l ∨ e ∈ In ∨ e ∈ Out) →
      (∃ T, Q T ∧ In ⊆ T ∧ Disjoint T Out) → Q (recover D l In Out) := by
  intro l
  induction l with
  | nil =>
    intro In Out hcov ⟨T, hQ, hIn, hOut⟩
    have : T = In := by
      apply le_antisymm _ hIn
      intro e he
      rcases hcov e with h | h | h
      · simp at h
      · exact h
      · exact absurd h (Finset.disjoint_left.1 hOut he)
    rw [← this]; exact hQ
  | cons e es ih =>
    intro In Out hcov hex
    simp only [recover]
    split_ifs with hq
    · apply ih
      · intro e'
        rcases hcov e' with h | h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
          · exact Or.inl h
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h))
        · exact Or.inr (Or.inr h)
      · exact (hD _ _).1 hq
    · apply ih
      · intro e'
        rcases hcov e' with h | h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem h))
      · obtain ⟨T, hQ, hIn, hOut⟩ := hex
        have he : e ∉ T := by
          intro heT
          apply hq
          rw [hD]
          exact ⟨T, hQ, Finset.insert_subset heT hIn, hOut⟩
        exact ⟨T, hQ, hIn, Finset.disjoint_insert_right.2 ⟨he, hOut⟩⟩

/-- The recovery uses exactly one decision query per element of the list. -/
def recoverQueries : List E → ℕ := List.length

end Pfaffian
