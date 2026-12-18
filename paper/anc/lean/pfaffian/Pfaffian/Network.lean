import Pfaffian.TU
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.Field.Basic

/-!
# Section 5: the network matrix `N = B⁻¹ C`

`B` records the baseline (first heads), a directed spanning tree; `C` records the alternative
arcs.  We give `N` explicitly: column `κ` is `β(tail κ) - β(second head κ)` where
`β(v) = B⁻¹ e_v` is the signed tree path from `v` to `z`.  We prove

* `B * N = C`, `N = B⁻¹ * C`, `det B = 1` (a network matrix with its representation);
* at most three nonzeros per column and entries in `{0, 1, -1}`;
* unit diagonal for loopless instances;
* equation (2): `det N[J,J] = d(T_J) / d(T_∅)`;
* Theorem 2 (hardness part): `N` is a `P₀`-matrix iff there is no two-linkage.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

/-- All principal minors are nonnegative (the `P₀` property). -/
def IsP0 {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K]
    (N : Matrix ι ι K) : Prop :=
  ∀ J : Finset ι, 0 ≤ (N.submatrix ((↑) : J → ι) ((↑) : J → ι)).det

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] (I : Instance V) {K : Type*} [Field K]

theorem B_eq_M : I.B K = I.M K I.baseline := by ext n κ; rfl

/-- The baseline matrix is invertible: `det B = d(T_∅) = 1`. -/
theorem det_B : (I.B K).det = 1 := by rw [B_eq_M]; exact det_baseline

/-- `β(v) = B⁻¹ e_v`: the signed path from `v` to `z` in the baseline tree. -/
def beta (o : Option I.Node) : I.Node → K :=
  match o with
  | none => 0
  | some (.v u) =>
    if u = I.y then -ev K (some (.v I.y)) else if u = I.x then -ev K (some (.v I.x))
    else if h : u ≠ I.x ∧ u ≠ I.y then ev K (some (.v u)) + ev K (some (.t (I.arc1 u h.1 h.2)))
    else 0
  | some .c1 => ev K (some .c1) - ev K (some (.v I.y))
  | some .c2 => ev K (some .c2) - ev K (some (.v I.x))
  | some .p => ev K (some .p)
  | some .q => ev K (some .q)
  | some (.t e) => ev K (some (.t e))

variable {I}

theorem B_mulVec_ev (κ : I.Node) :
    I.B K *ᵥ ev K (some κ) = ev K (I.tail κ) - ev K (I.head κ false) := by
  rw [B_eq_M, mulVec_ev_some]; rfl

theorem B_mulVec_beta (o : Option I.Node) : I.B K *ᵥ I.beta o = ev K o := by
  rcases o with _ | nd
  · simp [beta, ev_none]
  cases nd with
  | c1 => simp [beta, mulVec_sub, B_mulVec_ev, tail, head, ev_none]
  | c2 => simp [beta, mulVec_sub, B_mulVec_ev, tail, head, ev_none, I.hxy]
  | p => simp [beta, B_mulVec_ev, tail, head, ev_none]
  | q => simp [beta, B_mulVec_ev, tail, head, ev_none]
  | t e => simp [beta, B_mulVec_ev, tail, head, ev_none]
  | v u =>
    by_cases hy : u = I.y
    · subst hy; simp [beta, mulVec_neg, B_mulVec_ev, tail, head_vy, ev_none]
    · by_cases hx : u = I.x
      · subst hx; simp [beta, mulVec_neg, B_mulVec_ev, tail, head_vx, ev_none, hy]
      · simp only [beta, hy, hx, ite_false, ne_eq, not_false_eq_true, and_self, dite_true,
          mulVec_add, B_mulVec_ev, head_v_false hx hy]
        simp [tail, hx, hy, head, ev_none]

variable (I K) in
/-- The network matrix `N`, column by column. -/
def N : Matrix I.Node I.Node K := Matrix.of fun n κ => I.beta (I.tail κ) n - I.beta (I.head κ true) n

theorem B_mul_N : I.B K * I.N K = I.C K := by
  ext n κ
  rw [mul_apply_eq_mulVec]
  have : (fun j => I.N K j κ) = I.beta (I.tail κ) - I.beta (I.head κ true) := by
    funext j; simp [N]
  rw [this, mulVec_sub, B_mulVec_beta, B_mulVec_beta]
  simp [C, A, ev]

/-- `N = B⁻¹ C`. -/
theorem N_eq : I.N K = (I.B K)⁻¹ * I.C K := by
  rw [← B_mul_N, nonsing_inv_mul_cancel_left]
  rw [det_B]; exact isUnit_one

/-! ### Column supports -/

/-- A support set of `β(v)`. -/
def betaSupp (o : Option I.Node) : Finset I.Node :=
  match o with
  | none => ∅
  | some (.v u) =>
    if u = I.y then {.v I.y} else if u = I.x then {.v I.x}
    else if h : u ≠ I.x ∧ u ≠ I.y then {.v u, .t (I.arc1 u h.1 h.2)} else ∅
  | some .c1 => {.c1, .v I.y}
  | some .c2 => {.c2, .v I.x}
  | some .p => {.p}
  | some .q => {.q}
  | some (.t e) => {.t e}

theorem beta_eq_zero (o : Option I.Node) (n : I.Node) (hn : n ∉ betaSupp o) :
    I.beta o n = (0 : K) := by
  rcases o with _ | nd
  · rfl
  cases nd with
  | v u =>
    by_cases hy : u = I.y
    · subst hy; simp_all [beta, betaSupp, ev, eq_comm]
    · by_cases hx : u = I.x
      · subst hx; simp_all [beta, betaSupp, ev, eq_comm]
      · simp only [betaSupp, hy, hx, ite_false, ne_eq, not_false_eq_true, and_self, dite_true,
          Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [beta, hy, hx, ev, Ne.symm hn.1, Ne.symm hn.2]
  | _ => simp_all [beta, betaSupp, ev, eq_comm]

theorem card_betaSupp_tail_or_head (κ : I.Node) :
    (betaSupp (I.tail κ)).card ≤ 1 ∨ (betaSupp (I := I) (I.head κ true)).card ≤ 1 := by
  cases κ with
  | c1 => right; simp [head, betaSupp]
  | c2 => right; simp [head, betaSupp]
  | p => left; simp [tail, betaSupp]
  | q => left; simp [tail, betaSupp]
  | t e => left; simp [tail, betaSupp]
  | v u =>
    by_cases hy : u = I.y
    · subst hy; left; simp [tail, betaSupp]
    · by_cases hx : u = I.x
      · subst hx; left; simp [tail, betaSupp]
      · right
        rw [head_v_true hx hy]
        cases h2 : I.h2 u with
        | none => rw [out2_of_eq_none hx hy h2]; simp [betaSupp]
        | some w => rw [out2_of_eq_some hx hy h2]; simp [betaSupp]

theorem card_betaSupp (o : Option I.Node) : (betaSupp (I := I) o).card ≤ 2 := by
  rcases o with _ | nd
  · simp [betaSupp]
  cases nd with
  | v u =>
    simp only [betaSupp]
    split_ifs
    · simp
    · simp
    · exact Finset.card_le_two
    · simp
  | c1 => exact Finset.card_le_two
  | c2 => exact Finset.card_le_two
  | _ => simp [betaSupp]

/-- **At most three nonzeros per column**, including the diagonal. -/
theorem N_support (κ : I.Node) :
    ∃ S : Finset I.Node, S.card ≤ 3 ∧ ∀ n ∉ S, I.N K n κ = 0 := by
  refine ⟨betaSupp (I.tail κ) ∪ betaSupp (I.head κ true), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    rcases card_betaSupp_tail_or_head (I := I) κ with h | h
    · have := card_betaSupp (I := I) (I.head κ true); omega
    · have := card_betaSupp (I := I) (I.tail κ); omega
  · intro n h
    rw [Finset.mem_union, not_or] at h
    simp only [N, of_apply, beta_eq_zero _ n h.1, beta_eq_zero _ n h.2, sub_zero]

/-! ### Entries, by Cramer's rule and total unimodularity of `A` -/

/-- Replace the baseline arc of color `n` by the alternative arc of color `κ`. -/
def swapSel (n κ : I.Node) : I.Node → I.Node × Bool := fun j => if j = n then (κ, true) else (j, false)

theorem N_apply_eq_det (n κ : I.Node) :
    I.N K n κ = ((I.A K).submatrix id (swapSel n κ)).det := by
  have hN : I.N K n κ = ((I.B K)⁻¹ *ᵥ fun j => I.C K j κ) n := by
    rw [N_eq, mul_apply_eq_mulVec]
  rw [hN, Matrix.inv_def, det_B, Ring.inverse_one, one_smul, ← cramer_eq_adjugate_mulVec,
    cramer_apply]
  congr 1
  ext i j
  simp only [updateCol_apply, submatrix_apply, id, swapSel]
  split_ifs <;> rfl

/-- The entries of `N` are `0`, `1` or `-1`. -/
theorem N_entries (n κ : I.Node) : I.N K n κ = 0 ∨ I.N K n κ = 1 ∨ I.N K n κ = -1 := by
  have := ((isTotallyUnimodular_iff_fintype _).1 (I.A_isTotallyUnimodular (K := K)))
    I.Node id (swapSel n κ)
  rw [← N_apply_eq_det] at this
  obtain ⟨s, hs⟩ := this
  rcases s with _ | _ | _ <;> simp at hs <;> simp [← hs]

/-! ### Unit diagonal -/

/-- **Unit diagonal**: for a loopless instance every diagonal entry of `N` is `1`. -/
theorem N_diag (hloop : I.Loopless) (κ : I.Node) : I.N K κ κ = 1 := by
  cases κ with
  | c1 => simp [N, beta, tail, head, ev]
  | c2 => simp [N, beta, tail, head, ev]
  | p => simp [N, beta, tail, head, ev, I.hax, I.hay]
  | q => simp [N, beta, tail, head, ev, I.hbx, I.hby]
  | t e =>
    simp only [N, of_apply, tail, head, ite_true]
    by_cases hy : e.1.2 = I.y
    · simp [beta, hy, ev]
    · by_cases hx : e.1.2 = I.x
      · simp [beta, hx, ev, I.hxy]
      · have hne : (Node.t (I.arc1 e.1.2 hx hy) : I.Node) ≠ .t e := by
          intro h
          have h' := congrArg Subtype.val (Node.t.inj h)
          simp only [arc1, mkArc] at h'
          have hu : e.1.2 = e.1.1 := (Prod.ext_iff.1 h').1
          apply hloop e.1.1
          have := e.2
          rw [← hu] at this ⊢
          exact hu ▸ this
        simp [beta, hy, hx, ev, hne]
  | v u =>
    by_cases hy : u = I.y
    · subst hy; simp [N, beta, tail, head_vy, ev]
    · by_cases hx : u = I.x
      · subst hx; simp [N, beta, tail, head_vx, ev, hy]
      · simp only [N, of_apply, tail, hx, hy, or_self, ite_false, head_v_true hx hy]
        cases h2 : I.h2 u with
        | none => rw [out2_of_eq_none hx hy h2]; simp [beta, hx, hy, ev]
        | some w => rw [out2_of_eq_some hx hy h2]; simp [beta, hx, hy, ev]

/-! ### Equation (2) and Theorem 2 -/

omit [DecidableEq V] [Fintype V] in
theorem _root_.Pfaffian.det_congr_inst {ι : Type*} (d₁ d₂ : DecidableEq ι) (i₁ i₂ : Fintype ι)
    (A : Matrix ι ι K) : @Matrix.det ι d₁ i₁ K _ A = @Matrix.det ι d₂ i₂ K _ A := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  rfl

/-- `T_J`: switch exactly the colors in `J`. -/
def selOf (J : Finset I.Node) : I.Node → Bool := fun κ => decide (κ ∈ J)

/-- **Equation (2)**: `det N[J,J] = d(T_J) / d(T_∅)`. -/
theorem eq_two (J : Finset I.Node) :
    ((I.N K).submatrix ((↑) : J → I.Node) ((↑) : J → I.Node)).det =
      d (I.A K) (I.P K) (I.Tsel (selOf J)) / d (I.A K) (I.P K) (I.Tsel I.baseline) := by
  rw [d_Tsel, d_Tsel, det_baseline, div_one]
  let X : Matrix I.Node I.Node K := Matrix.of fun i κ => if κ ∈ J then I.N K i κ else (1 : Matrix I.Node I.Node K) i κ
  have hBX : I.B K * X = I.M K (selOf J) := by
    ext n κ
    rw [mul_apply_eq_mulVec]
    by_cases hκ : κ ∈ J
    · have : (fun j => X j κ) = fun j => I.N K j κ := by funext j; simp [X, hκ]
      rw [this, ← mul_apply_eq_mulVec, B_mul_N]
      simp [C, A, M, next, selOf, hκ]
    · have : (fun j => X j κ) = ev K (some κ) := by
        funext j; simp [X, hκ, ev, Matrix.one_apply, eq_comm]
      rw [this, B_mulVec_ev]
      simp [M, next, selOf, hκ, ev]
  rw [← hBX, det_mul, det_B, one_mul, twoBlockTriangular_det' X (· ∈ J)]
  · have h2 : (toSquareBlockProp X fun i => i ∉ J) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp, toBlock_apply, X, hj, Matrix.one_apply]
    have h1 : toSquareBlockProp X (· ∈ J) =
        (I.N K).submatrix ((↑) : J → I.Node) ((↑) : J → I.Node) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [toSquareBlockProp, toBlock_apply, submatrix_apply, X, of_apply, ite_eq_left hj]
    rw [h2, det_one, mul_one, h1]
    exact det_congr_inst (ι := {i // i ∈ J}) _ _ _ _ _
  · intro i hi j hj
    simp [X, hj, Matrix.one_apply]
    rintro rfl; exact hj hi

theorem selOf_eq (χ : I.Node → Bool) : selOf (Finset.univ.filter fun κ => χ κ = true) = χ := by
  funext κ; simp [selOf]

/-- **Theorem 2**, hardness part: the network matrix `N` of the
construction is a `P₀`-matrix iff the instance has no directed two-linkage. -/
theorem theorem2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsP0 (I.N K) ↔ ¬ I.HasLinkage := by
  constructor
  · intro hP h
    obtain ⟨χ, hχ⟩ := negative_of_linkage (K := K) h
    have := hP (Finset.univ.filter fun κ => χ κ = true)
    rw [eq_two, d_Tsel, d_Tsel, det_baseline, div_one, selOf_eq, hχ] at this
    norm_num at this
  · intro h J
    rw [eq_two, d_Tsel, d_Tsel, det_baseline, div_one]
    by_cases h0 : (I.M K (selOf J)).det = 0
    · rw [h0]
    rcases lemma4 (selOf J) h0 with ⟨-, -, h1⟩ | ⟨-, -, h1⟩
    · rw [h1]; exact zero_le_one
    · exact absurd (linkage_of_negative _ h1) h

end Instance

end Pfaffian
