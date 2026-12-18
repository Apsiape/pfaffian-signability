import Pfaffian.Theorem1
import Pfaffian.TU
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat

/-!
# The matroid corollary, conditional form

Section 4.1 states Webb's definition.
This file uses the following representation-level formulations.

* `SameBases A A'`: the two matrices have the same `r`-element column bases (they represent the
  same matroid);
* `WebbPfaffian A P`: there are totally unimodular `A', P'` with the same bases as `A, P` such
  that `(A', P')` is Pfaffian.

The uniqueness of totally unimodular representations up to row operations and column signs
(proved in the paper's own argument, and classical for regular matroids) is the
named hypothesis `TURepUnique`; it is not proved here.  Under it, Webb-Pfaffian is equivalent to
signability of the given representations, hence for the construction to the
absence of a two-linkage.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

variable {m E : Type*} [Fintype m] [DecidableEq m] [Fintype E] [DecidableEq E]

/-- `T` is a column basis of `A`. -/
def IsBasis (A : Matrix m E ℚ) (T : Finset E) : Prop := IsCommonBasis A A T

/-- `A` and `A'` represent the same matroid on `E`. -/
def SameBases (A A' : Matrix m E ℚ) : Prop := ∀ T, IsBasis A T ↔ IsBasis A' T

/-- **Named hypothesis** (uniqueness of TU representations): two totally
unimodular matrices of full row rank with the same column matroid differ by an invertible row
operation and column signs. -/
def TURepUnique (m E : Type*) [Fintype m] [DecidableEq m] [Fintype E] [DecidableEq E] : Prop :=
  ∀ A A' : Matrix m E ℚ, A.IsTotallyUnimodular → A'.IsTotallyUnimodular →
    (∃ T, IsBasis A T) → SameBases A A' →
      ∃ R : Matrix m m ℚ, R.det ≠ 0 ∧ ∃ ε : E → ℚ, IsSigning ε ∧ A' = R * signCols A ε

/-- Our reading of "Pfaffian matroid pair in Webb's sense" for the matroids represented by
`A` and `P`. -/
def WebbPfaffian (A P : Matrix m E ℚ) : Prop :=
  ∃ A' P' : Matrix m E ℚ, A'.IsTotallyUnimodular ∧ P'.IsTotallyUnimodular ∧
    SameBases A A' ∧ SameBases P P' ∧ IsPfaffian A' P'

theorem dSel_mul_left (R : Matrix m m ℚ) (A P : Matrix m E ℚ) (σ : m → E) :
    dSel (R * A) P σ = R.det * dSel A P σ := by
  have : (R * A).submatrix id σ = R * A.submatrix id σ := by ext i j; rfl
  rw [dSel, dSel, this, det_mul, mul_assoc]

theorem d_mul_left (R : Matrix m m ℚ) (A P : Matrix m E ℚ) (T : Finset E) :
    d (R * A) P T = R.det * d A P T := by
  by_cases h : T.card = Fintype.card m
  · simp only [d, h, ↓reduceDIte, dSel_mul_left]
  · simp [d, h]

theorem d_comm (A P : Matrix m E ℚ) (T : Finset E) : d A P T = d P A T := by
  by_cases h : T.card = Fintype.card m
  · simp only [d, h, ↓reduceDIte, dSel, mul_comm]
  · simp [d, h]

theorem signCols_isTotallyUnimodular {A : Matrix m E ℚ} (hA : A.IsTotallyUnimodular)
    {ε : E → ℚ} (hε : IsSigning ε) : (signCols A ε).IsTotallyUnimodular := by
  intro k f g hf hg
  have : (signCols A ε).submatrix f g = Matrix.of fun i j => ε (g j) * (A.submatrix f g) i j := by
    ext i j; simp [signCols, mul_comm]
  rw [this, det_mul_row]
  obtain ⟨s, hs⟩ := hA k f g hf hg
  have hprod : (∏ j, ε (g j)) = 1 ∨ (∏ j, ε (g j)) = -1 := by
    have : (∏ j, ε (g j)) * (∏ j, ε (g j)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => by rcases hε (g j) with h | h <;> simp [h]
    exact mul_self_eq_one_iff.1 this
  rcases hprod with h | h
  · exact ⟨s, by rw [h, one_mul, hs]⟩
  · exact ⟨-s, by rw [h, ← hs]; simp⟩

theorem sameBases_signCols (A : Matrix m E ℚ) {ε : E → ℚ} (hε : IsSigning ε) :
    SameBases A (signCols A ε) := by
  intro T
  have h : d (signCols A ε) (signCols A ε) T = d A A T := by
    rw [d_signCols_both, d_signCols,
      Finset.prod_eq_one fun e _ => by rcases hε e with h | h <;> simp [h], one_mul]
  unfold IsBasis IsCommonBasis
  rw [h]

/-- **Corollary, representation-level content**: under uniqueness of TU
representations, a pair of totally unimodular matrices of full row rank is Pfaffian in Webb's
sense iff it is signable. -/
theorem webbPfaffian_iff_isSignable (hU : TURepUnique m E) {A P : Matrix m E ℚ}
    (hA : A.IsTotallyUnimodular) (hP : P.IsTotallyUnimodular) (hAb : ∃ T, IsBasis A T)
    (hPb : ∃ T, IsBasis P T) : WebbPfaffian A P ↔ IsSignable A P := by
  constructor
  · rintro ⟨A', P', hA', hP', hAA', hPP', hpf⟩
    obtain ⟨R, hR, ε, hε, rfl⟩ := hU A A' hA hA' hAb hAA'
    obtain ⟨R', hR', δ, hδ, rfl⟩ := hU P P' hP hP' hPb hPP'
    refine ⟨fun e => ε e * δ e, fun e => ?_, ?_⟩
    · rcases hε e with h | h <;> rcases hδ e with h' | h' <;> simp [h, h']
    · rw [← isPfaffian_signCols_both]
      intro T T' hT hT'
      have key : ∀ T, d (R * signCols A ε) (R' * signCols P δ) T =
          (R.det * R'.det) * d (signCols A ε) (signCols P δ) T := by
        intro T
        rw [d_mul_left, d_comm, d_mul_left, d_comm]; ring
      have hc : R.det * R'.det ≠ 0 := mul_ne_zero hR hR'
      have hb : ∀ T, IsCommonBasis (signCols A ε) (signCols P δ) T →
          IsCommonBasis (R * signCols A ε) (R' * signCols P δ) T := by
        rintro T ⟨h1, h2⟩
        exact ⟨h1, by rw [key]; exact mul_ne_zero hc h2⟩
      have := hpf T T' (hb T hT) (hb T' hT')
      rw [key, key] at this
      exact mul_left_cancel₀ hc this
  · rintro ⟨ε, hε, hpf⟩
    exact ⟨signCols A ε, P, signCols_isTotallyUnimodular hA hε, hP,
      sameBases_signCols A hε, fun T => Iff.rfl, hpf⟩

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] (I : Instance V)

/-- **Corollary**, conditional on `TURepUnique`: the graphic matroid of the
construction paired with the partition matroid (two-element parts, rank one each) is Pfaffian
in Webb's sense iff the instance has no directed two-linkage. -/
theorem webb_corollary (hU : TURepUnique I.Node (I.Node × Bool)) :
    WebbPfaffian (I.A ℚ) (I.P ℚ) ↔ ¬ I.HasLinkage := by
  have hAb : ∃ T, IsBasis (I.A ℚ) T := by
    refine ⟨I.Tsel I.baseline, I.card_Tsel _, ?_⟩
    rw [d_eq_dSel (I.A ℚ) (I.A ℚ) (T := I.Tsel I.baseline) (I.sel_injective _) rfl, dSel]
    have h1 : ((I.A ℚ).submatrix id (I.sel I.baseline)).det = (I.M ℚ I.baseline).det := rfl
    rw [h1, det_baseline]; norm_num
  have hPb : ∃ T, IsBasis (I.P ℚ) T := by
    refine ⟨I.Tsel I.baseline, I.card_Tsel _, ?_⟩
    rw [d_eq_dSel (I.P ℚ) (I.P ℚ) (T := I.Tsel I.baseline) (I.sel_injective _) rfl, dSel]
    have : (I.P ℚ).submatrix id (I.sel I.baseline) = 1 := by
      ext n κ; simp [P, sel, Matrix.one_apply, eq_comm]
    rw [this, det_one]; norm_num
  rw [webbPfaffian_iff_isSignable hU I.A_isTotallyUnimodular I.P_isTotallyUnimodular hAb hPb,
    ← not_iff_not, not_not, theorem1_signable (K := ℚ)]

end Instance

end Pfaffian
