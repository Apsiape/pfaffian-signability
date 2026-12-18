import Pfaffian.Basic
import Pfaffian.LinearSystem
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Proposition 3: signability as a linear system over `𝔽₂`, and the `|E|+1` certificate

Section 2 proves the general certificate bound. Section 4.1 treats at most three
common bases with products agreeing up to sign.

Over a general field we replace "equal magnitudes" by `d T = ± d T₀` and `sgn d(T) ≠ sgn d(T₀)` by
`d T ≠ d T₀`; over `ℚ` these are the same conditions.  The certificate theorem
`not_isSignable_iff_certificate` holds over every field.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

variable {K : Type*} [Field K] {m E : Type*} [Fintype m] [DecidableEq m] [Fintype E]
  [DecidableEq E]

/-- Incidence vector `1_T` over `𝔽₂`. -/
def ind (T : Finset E) : E → ZMod 2 := fun e => if e ∈ T then 1 else 0

/-- Coefficient row `1_T + 1_{T₀}` of equation (1). -/
def rowVec (T₀ T : Finset E) : E → ZMod 2 := ind T + ind T₀

/-- Right side of equation (1): `[sgn d(T) ≠ sgn d(T₀)]`, i.e. `[d(T) ≠ d(T₀)]` when the
magnitudes agree. -/
noncomputable def rhs (A P : Matrix m E K) (T₀ T : Finset E) : ZMod 2 :=
  haveI := Classical.propDecidable (d A P T = d A P T₀)
  if d A P T = d A P T₀ then 0 else 1

/-- `(-1)^a` for `a ∈ 𝔽₂`. -/
def sgn2 (a : ZMod 2) : K := if a = 0 then 1 else -1

theorem one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

theorem one_ne_zero_zmod2 : (1 : ZMod 2) ≠ 0 := by decide

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem sgn2_zero : (sgn2 0 : K) = 1 := by simp [sgn2]

@[simp] theorem sgn2_one : (sgn2 1 : K) = -1 := by simp [sgn2]

theorem sgn2_add (a b : ZMod 2) : (sgn2 (a + b) : K) = sgn2 a * sgn2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [one_add_one_zmod2]

/-- The signing encoded by `s ∈ 𝔽₂^E`: column `e` gets sign `(-1)^{s_e}`. -/
def signOf (s : E → ZMod 2) : E → K := fun e => sgn2 (s e)

theorem isSigning_signOf (s : E → ZMod 2) : IsSigning (signOf (K := K) s) := by
  intro e; unfold signOf sgn2; split_ifs <;> simp

theorem ind_dotProduct (T : Finset E) (s : E → ZMod 2) : ind T ⬝ᵥ s = ∑ e ∈ T, s e := by
  simp [dotProduct, ind, Finset.sum_ite_mem]

theorem prod_signOf (T : Finset E) (s : E → ZMod 2) :
    ∏ e ∈ T, signOf (K := K) s e = sgn2 (ind T ⬝ᵥ s) := by
  rw [ind_dotProduct]
  induction T using Finset.induction_on with
  | empty => simp [sgn2]
  | insert a T ha ih => rw [prod_insert ha, sum_insert ha, sgn2_add, ih]; rfl

/-- Every signing is of the form `signOf s`. -/
theorem exists_signOf {ε : E → K} (hε : IsSigning ε) : ∃ s : E → ZMod 2, signOf s = ε := by
  classical
  refine ⟨fun e => if ε e = 1 then 0 else 1, funext fun e => ?_⟩
  unfold signOf sgn2
  by_cases h : ε e = 1
  · simp [h]
  · rcases hε e with h' | h'
    · exact absurd h' h
    · show (if (if ε e = 1 then (0 : ZMod 2) else 1) = 0 then (1 : K) else -1) = ε e
      rw [ite_eq_right h, ite_eq_right one_ne_zero_zmod2, h']

theorem sum_rowVec (T₀ T : Finset E) (h : T.card = T₀.card) : ∑ e, rowVec T₀ T e = 0 := by
  simp only [rowVec, Pi.add_apply, Finset.sum_add_distrib, ind, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, h]
  rw [← two_mul]
  exact mul_eq_zero_of_left (by decide) _

theorem rowVec_eq_zero_iff (T₀ T : Finset E) : rowVec T₀ T = 0 ↔ T = T₀ := by
  constructor
  · intro h
    ext e
    have := congrFun h e
    simp only [rowVec, ind, Pi.add_apply, Pi.zero_apply] at this
    by_cases h1 : e ∈ T <;> by_cases h2 : e ∈ T₀ <;> simp_all [one_add_one_zmod2]
  · rintro rfl
    ext e
    simp only [rowVec, ind, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> decide

theorem rowVec_inj (T₀ T T' : Finset E) : rowVec T₀ T = rowVec T₀ T' ↔ T = T' := by
  constructor
  · intro h
    ext e
    have := congrFun h e
    simp only [rowVec, ind, Pi.add_apply, add_left_inj] at this
    by_cases h1 : e ∈ T <;> by_cases h2 : e ∈ T' <;> simp_all
  · rintro rfl; rfl

/-- **Equation (1)**.  If `T₀, T` are common bases with `d T = ± d T₀`, the
signing `(-1)^s` gives them equal products iff `(1_T + 1_{T₀})ᵀ s = [d T ≠ d T₀]` over `𝔽₂`. -/
theorem eq_one (h2 : (-1 : K) ≠ 1) {A P : Matrix m E K} {T₀ T : Finset E}
    (hT₀ : IsCommonBasis A P T₀) (hmag : d A P T = d A P T₀ ∨ d A P T = -d A P T₀)
    (s : E → ZMod 2) :
    d (signCols A (signOf s)) P T = d (signCols A (signOf s)) P T₀ ↔
      rowVec T₀ T ⬝ᵥ s = rhs A P T₀ T := by
  have hD := hT₀.2
  have hr1 : d A P T = d A P T₀ → rhs A P T₀ T = 0 := fun h => by unfold rhs; simp [h]
  have hr2 : d A P T ≠ d A P T₀ → rhs A P T₀ T = 1 := fun h => by unfold rhs; simp [h]
  rw [d_signCols, d_signCols, prod_signOf, prod_signOf, rowVec, add_dotProduct]
  set D := d A P T₀
  have hneg : -D ≠ D := by
    intro h; apply h2
    have : (-1 : K) * D = 1 * D := by linear_combination h
    exact mul_right_cancel₀ hD this
  have h2' : (1 : K) ≠ -1 := fun h => h2 h.symm
  generalize ind T ⬝ᵥ s = a
  generalize ind T₀ ⬝ᵥ s = b
  rcases hmag with h | h
  · rw [hr1 h, h]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [hneg, hneg.symm, one_add_one_zmod2]
  · rw [hr2 (h ▸ hneg), h]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [hneg, hneg.symm, one_add_one_zmod2]

/-- All equations (1) together are necessary and sufficient. -/
theorem isPfaffian_signOf_iff (h2 : (-1 : K) ≠ 1) {A P : Matrix m E K} {T₀ : Finset E}
    (hT₀ : IsCommonBasis A P T₀)
    (hmag : ∀ T, IsCommonBasis A P T → d A P T = d A P T₀ ∨ d A P T = -d A P T₀)
    (s : E → ZMod 2) :
    IsPfaffian (signCols A (signOf s)) P ↔
      ∀ T, IsCommonBasis A P T → rowVec T₀ T ⬝ᵥ s = rhs A P T₀ T := by
  have hs := isSigning_signOf (K := K) s
  constructor
  · intro h T hT
    rw [← eq_one h2 hT₀ (hmag T hT)]
    exact h T T₀ ((isCommonBasis_signCols hs T).2 hT) ((isCommonBasis_signCols hs T₀).2 hT₀)
  · intro h T T' hT hT'
    rw [isCommonBasis_signCols hs] at hT hT'
    rw [(eq_one h2 hT₀ (hmag T hT) s).2 (h T hT), (eq_one h2 hT₀ (hmag T' hT') s).2 (h T' hT')]

/-- Signability is the solvability of the `𝔽₂` system (1). -/
theorem isSignable_iff_solvable (h2 : (-1 : K) ≠ 1) {A P : Matrix m E K} {T₀ : Finset E}
    (hT₀ : IsCommonBasis A P T₀)
    (hmag : ∀ T, IsCommonBasis A P T → d A P T = d A P T₀ ∨ d A P T = -d A P T₀) :
    IsSignable A P ↔ ∃ s : E → ZMod 2, ∀ T, IsCommonBasis A P T →
      rowVec T₀ T ⬝ᵥ s = rhs A P T₀ T := by
  constructor
  · rintro ⟨ε, hε, hP⟩
    obtain ⟨s, rfl⟩ := exists_signOf hε
    exact ⟨s, (isPfaffian_signOf_iff h2 hT₀ hmag s).1 hP⟩
  · rintro ⟨s, hs⟩
    exact ⟨signOf s, isSigning_signOf s, (isPfaffian_signOf_iff h2 hT₀ hmag s).2 hs⟩

/-- The functional `(v, b) ↦ ∑ v_e`. -/
def sumFst (E : Type*) [Fintype E] : ((E → ZMod 2) × ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun w := ∑ e, w.1 e
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- The augmented rows `(v, b)` with `∑ v_e = 0`. -/
def evenSubspace (E : Type*) [Fintype E] : Submodule (ZMod 2) ((E → ZMod 2) × ZMod 2) :=
  LinearMap.ker (sumFst E)

theorem mem_evenSubspace (w : (E → ZMod 2) × ZMod 2) : w ∈ evenSubspace E ↔ ∑ e, w.1 e = 0 :=
  Iff.rfl

/-- For `E ≠ ∅` the space of even coefficient rows in Proposition 3 has dimension `|E|`. -/
theorem finrank_evenSubspace [Nonempty E] : Module.finrank (ZMod 2) (evenSubspace E) =
    Fintype.card E := by
  have hsurj : Function.Surjective (sumFst E) := by
    intro c
    obtain ⟨e₀⟩ := ‹Nonempty E›
    refine ⟨(Pi.single e₀ c, 0), ?_⟩
    simp [sumFst]
  have h := LinearMap.finrank_range_add_finrank_ker (sumFst E)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h
  unfold evenSubspace
  omega

/-- **Proposition 3**, certificate part: a pair is not signable iff some family
of at most `|E| + 1` common bases admits no signing making their products equal.  Holds over
every field. -/
theorem not_isSignable_iff_certificate (A P : Matrix m E K) :
    ¬ IsSignable A P ↔ ∃ F : Finset (Finset E), F.card ≤ Fintype.card E + 1 ∧
      (∀ T ∈ F, IsCommonBasis A P T) ∧
      ∀ ε : E → K, IsSigning ε →
        ∃ T ∈ F, ∃ T' ∈ F, d (signCols A ε) P T ≠ d (signCols A ε) P T' := by
  constructor
  swap
  · rintro ⟨F, -, hF, hcert⟩ ⟨ε, hε, hP⟩
    obtain ⟨T, hT, T', hT', hne⟩ := hcert ε hε
    exact hne (hP T T' ((isCommonBasis_signCols hε T).2 (hF T hT))
      ((isCommonBasis_signCols hε T').2 (hF T' hT')))
  intro hns
  have hnP : ¬ IsPfaffian A P := fun h => hns h.isSignable
  obtain ⟨T₁, T₂, hT₁, hT₂, hne₁₂⟩ := (not_isPfaffian_iff A P).1 hnP
  have hT12 : T₁ ≠ T₂ := fun h => hne₁₂ (by rw [h])
  have hE : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    exact hT12 (by ext e; exact isEmptyElim e)
  have hcardE : 1 ≤ Fintype.card E := Fintype.card_pos
  -- two bases suffice whenever the signing cannot repair the pair `T₁, T₂`
  by_cases hchar : (-1 : K) = 1
  · refine ⟨{T₁, T₂}, ?_, ?_, ?_⟩
    · exact (Finset.card_le_two).trans (by omega)
    · intro T hT; simp at hT; rcases hT with rfl | rfl <;> assumption
    · intro ε hε
      have : signCols A ε = A := by
        ext i e; rcases hε e with h | h <;> simp [signCols, h, hchar]
      exact ⟨T₁, by simp, T₂, by simp, by rwa [this]⟩
  by_cases hmag : ∀ T, IsCommonBasis A P T → d A P T = d A P T₁ ∨ d A P T = -d A P T₁
  · -- equal magnitudes: binary elimination
    set W : Set ((E → ZMod 2) × ZMod 2) :=
      {w | ∃ T, IsCommonBasis A P T ∧ (rowVec T₁ T, rhs A P T₁ T) = w} with hW
    have hinc : ¬ Consistent W := by
      rintro ⟨s, hs⟩
      apply hns
      refine (isSignable_iff_solvable hchar hT₁ hmag).2 ⟨s, fun T hT => ?_⟩
      exact hs _ ⟨T, hT, rfl⟩
    have hWH : W ⊆ evenSubspace E := by
      rintro w ⟨T, hT, rfl⟩
      show _ ∈ evenSubspace E
      rw [mem_evenSubspace]
      exact sum_rowVec T₁ T (hT.1.trans hT₁.1.symm)
    obtain ⟨W', hW'W, hW'card, hW'inc⟩ := exists_small_inconsistent _ W hWH hinc
    rw [finrank_evenSubspace] at hW'card
    have hch : ∀ w ∈ W', ∃ T, IsCommonBasis A P T ∧ (rowVec T₁ T, rhs A P T₁ T) = w :=
      fun w hw => hW'W hw
    choose! f hf using hch
    refine ⟨insert T₁ (W'.image f), ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := W') (f := f); omega)
    · intro T hT
      rw [Finset.mem_insert, Finset.mem_image] at hT
      rcases hT with rfl | ⟨w, hw, rfl⟩
      · exact hT₁
      · exact (hf w hw).1
    · intro ε hε
      by_contra hall
      push Not at hall
      obtain ⟨s, rfl⟩ := exists_signOf hε
      apply hW'inc
      refine ⟨s, fun w hw => ?_⟩
      have hTw := hf w hw
      have heq := hall (f w) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hw)) T₁
        (Finset.mem_insert_self _ _)
      rw [eq_one hchar hT₁ (hmag _ hTw.1)] at heq
      rw [← hTw.2]
      exact heq
  · -- unequal magnitudes: two bases suffice
    push Not at hmag
    obtain ⟨T, hT, hTa, hTb⟩ := hmag
    refine ⟨{T₁, T}, (Finset.card_le_two).trans (by omega), ?_, ?_⟩
    · intro T' hT'; simp at hT'; rcases hT' with rfl | rfl <;> assumption
    · intro ε hε
      refine ⟨T₁, by simp, T, by simp, ?_⟩
      rw [d_signCols, d_signCols]
      intro h
      have hsq₁ := prod_signing_sq hε T₁
      have hsq := prod_signing_sq hε T
      set c₁ := ∏ e ∈ T₁, ε e
      set c := ∏ e ∈ T, ε e
      have hdT : d A P T = (c * c₁) * d A P T₁ := by
        linear_combination (-c) * h - d A P T * hsq
      have hcc : (c * c₁) * (c * c₁) = 1 := by linear_combination c * c * hsq₁ + hsq
      rcases mul_self_eq_one_iff.1 hcc with h1 | h1
      · exact hTa (by rw [hdT, h1, one_mul])
      · exact hTb (by rw [hdT, h1, neg_one_mul])

theorem consistent_single (v : E → ZMod 2) (b : ZMod 2) (hv : v ≠ 0) :
    ∃ s : E → ZMod 2, v ⬝ᵥ s = b := by
  have : Consistent ({(v, b)} : Set ((E → ZMod 2) × ZMod 2)) := by
    rw [consistent_iff_notMem_span, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at hc
    rcases zmod2_cases c with rfl | rfl
    · simp at hc
    · exact hv (by simpa using hc.1)
  obtain ⟨s, hs⟩ := this
  exact ⟨s, hs _ rfl⟩

/-- Two distinct nonzero rows over `𝔽₂` are independent, so any right sides are attainable. -/
theorem consistent_pair (v₁ v₂ : E → ZMod 2) (b₁ b₂ : ZMod 2) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (h₁₂ : v₁ ≠ v₂) : ∃ s : E → ZMod 2, v₁ ⬝ᵥ s = b₁ ∧ v₂ ⬝ᵥ s = b₂ := by
  have : Consistent ({(v₁, b₁), (v₂, b₂)} : Set ((E → ZMod 2) × ZMod 2)) := by
    rw [consistent_iff_notMem_span, Submodule.mem_span_pair]
    rintro ⟨c, c', hc⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq] at hc
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases c' with rfl | rfl
    · simp at hc
    · exact h₂ (by simpa using hc.1)
    · exact h₁ (by simpa using hc.1)
    · apply h₁₂
      have := hc.1
      simp only [one_smul] at this
      have h' : v₁ = -v₂ := eq_neg_of_add_eq_zero_left this
      rw [h']
      ext e
      exact ZModModule.neg_eq_self (v₂ e)
  obtain ⟨s, hs⟩ := this
  exact ⟨s, hs (v₁, b₁) (by simp), hs (v₂, b₂) (by simp)⟩

/-- Proposition 6. Any family of at most three common bases with equal magnitudes of `d`
can be made to agree by one signing.  Hence an inconsistent family has at least four
members, and Proposition 6 (four common bases) is optimal. -/
theorem signable_of_card_le_three {A P : Matrix m E K} (F : Finset (Finset E))
    (hF : F.card ≤ 3) (hc : ∀ T ∈ F, IsCommonBasis A P T)
    (hmag : ∀ T ∈ F, ∀ T' ∈ F, d A P T = d A P T' ∨ d A P T = -d A P T') :
    ∃ ε : E → K, IsSigning ε ∧ ∀ T ∈ F, ∀ T' ∈ F,
      d (signCols A ε) P T = d (signCols A ε) P T' := by
  by_cases hchar : (-1 : K) = 1
  · refine ⟨fun _ => 1, isSigning_one, fun T hT T' hT' => ?_⟩
    rw [signCols_one]
    rcases hmag T hT T' hT' with h | h
    · exact h
    · rw [h, ← neg_one_mul, hchar, one_mul]
  rcases F.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · exact ⟨fun _ => 1, isSigning_one, by simp⟩
  -- it suffices to make every member agree with `T₀`
  suffices hs : ∃ s : E → ZMod 2, ∀ T ∈ F, rowVec T₀ T ⬝ᵥ s = rhs A P T₀ T by
    obtain ⟨s, hs⟩ := hs
    refine ⟨signOf s, isSigning_signOf s, fun T hT T' hT' => ?_⟩
    rw [(eq_one hchar (hc T₀ hT₀) (hmag T hT T₀ hT₀) s).2 (hs T hT),
      (eq_one hchar (hc T₀ hT₀) (hmag T' hT' T₀ hT₀) s).2 (hs T' hT')]
  have hrest : (F.erase T₀).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hT₀]; omega
  have hT₀row : ∀ s : E → ZMod 2, rowVec T₀ T₀ ⬝ᵥ s = rhs A P T₀ T₀ := by
    intro s; rw [(rowVec_eq_zero_iff T₀ T₀).2 rfl]; simp [rhs]
  have hmemF : ∀ T ∈ F, T = T₀ ∨ T ∈ F.erase T₀ := by
    intro T hT
    by_cases h : T = T₀
    · exact Or.inl h
    · exact Or.inr (Finset.mem_erase.2 ⟨h, hT⟩)
  interval_cases hk : (F.erase T₀).card
  · refine ⟨0, fun T hT => ?_⟩
    rcases hmemF T hT with rfl | h
    · exact hT₀row 0
    · rw [Finset.card_eq_zero] at hk; simp [hk] at h
  · obtain ⟨T₁, hT₁⟩ := Finset.card_eq_one.1 hk
    have h1 : T₁ ∈ F.erase T₀ := by rw [hT₁]; simp
    have hv : rowVec T₀ T₁ ≠ 0 := fun h => (Finset.mem_erase.1 h1).1 ((rowVec_eq_zero_iff _ _).1 h)
    obtain ⟨s, hs⟩ := consistent_single _ (rhs A P T₀ T₁) hv
    refine ⟨s, fun T hT => ?_⟩
    rcases hmemF T hT with rfl | h
    · exact hT₀row s
    · rw [hT₁, Finset.mem_singleton] at h; rw [h]; exact hs
  · obtain ⟨T₁, T₂, h12, hT12⟩ := Finset.card_eq_two.1 hk
    have h1 : T₁ ∈ F.erase T₀ := by rw [hT12]; simp
    have h2 : T₂ ∈ F.erase T₀ := by rw [hT12]; simp
    have hv1 : rowVec T₀ T₁ ≠ 0 :=
      fun h => (Finset.mem_erase.1 h1).1 ((rowVec_eq_zero_iff _ _).1 h)
    have hv2 : rowVec T₀ T₂ ≠ 0 :=
      fun h => (Finset.mem_erase.1 h2).1 ((rowVec_eq_zero_iff _ _).1 h)
    have hv12 : rowVec T₀ T₁ ≠ rowVec T₀ T₂ := fun h => h12 ((rowVec_inj _ _ _).1 h)
    obtain ⟨s, hs1, hs2⟩ := consistent_pair _ _ (rhs A P T₀ T₁) (rhs A P T₀ T₂) hv1 hv2 hv12
    refine ⟨s, fun T hT => ?_⟩
    rcases hmemF T hT with rfl | h
    · exact hT₀row s
    · rw [hT12] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hs1
      · exact hs2

end Pfaffian
