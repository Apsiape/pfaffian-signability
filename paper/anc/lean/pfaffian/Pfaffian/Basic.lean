import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm

/-!
# Section 2: common bases, `d(T)`, Pfaffian pairs, signings

Paper: "Pfaffian testing and signability for matrix pairs are coNP-complete",
Section 1 and Section 2.

Rows are indexed by a finite type `m` (the paper's `r` rows), columns by a finite type `E`.
For a column set `T` with `|T| = r` we put `d(T) = det A[T] * det P[T]`.  The paper orders the
columns of `T` as in `E`; since the same column order is used in both factors, `d(T)` does not
depend on it.  We define `d` with an arbitrary bijection `m ≃ T` and prove
(`d_eq_dSel`) that every injective selection `σ : m → E` with image `T` gives the same value.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

variable {K : Type*} [Field K] {m E : Type*} [Fintype m] [DecidableEq m] [Fintype E]
  [DecidableEq E]

/-- The determinant product along an (ordered) column selection `σ : m → E`. -/
def dSel (A P : Matrix m E K) (σ : m → E) : K :=
  (A.submatrix id σ).det * (P.submatrix id σ).det

/-- A fixed bijection between the row index type and a column set of the right size. -/
noncomputable def colEquiv (T : Finset E) (h : T.card = Fintype.card m) : m ≃ T :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, h])

/-- `d(T) = det A[T] det P[T]`, for `|T| = r`; it is `0` otherwise
(such `T` never occur in the paper). -/
noncomputable def d (A P : Matrix m E K) (T : Finset E) : K :=
  if h : T.card = Fintype.card m then dSel A P (fun i => (colEquiv T h i : E)) else 0

/-- Simultaneous column permutation does not change the product of the two determinants. -/
theorem dSel_comp_perm (A P : Matrix m E K) (σ : m → E) (π : Equiv.Perm m) :
    dSel A P (σ ∘ π) = dSel A P σ := by
  unfold dSel
  have hA : A.submatrix id (σ ∘ π) = (A.submatrix id σ).submatrix id π := by
    ext i j; rfl
  have hP : P.submatrix id (σ ∘ π) = (P.submatrix id σ).submatrix id π := by
    ext i j; rfl
  rw [hA, hP, det_permute', det_permute']
  have : ((Equiv.Perm.sign π : ℤ) : K) * ((Equiv.Perm.sign π : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  linear_combination ((A.submatrix id σ).det * (P.submatrix id σ).det) * this

/-- `d(T)` is computed by any injective selection of the columns of `T`, in any order. -/
theorem d_eq_dSel (A P : Matrix m E K) {T : Finset E} {σ : m → E} (hσ : Function.Injective σ)
    (hT : Finset.univ.image σ = T) : d A P T = dSel A P σ := by
  have hcard : T.card = Fintype.card m := by
    rw [← hT, Finset.card_image_of_injective _ hσ, Finset.card_univ]
  have hmem : ∀ i, σ i ∈ T := fun i => hT ▸ Finset.mem_image_of_mem σ (Finset.mem_univ i)
  set τ : m → E := fun i => (colEquiv T hcard i : E) with hτ
  let π₀ : m → m := fun i => (colEquiv T hcard).symm ⟨σ i, hmem i⟩
  have hπ₀ : Function.Injective π₀ := by
    intro i j hij
    apply hσ
    have := congrArg (fun t => ((colEquiv T hcard) t : E)) hij
    simpa [π₀] using this
  let π : Equiv.Perm m := Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hπ₀)
  have hσπ : σ = τ ∘ π := by
    funext i
    simp [τ, π, π₀]
  rw [hσπ, dSel_comp_perm]
  simp only [d, hcard, ↓reduceDIte, τ]

/-- `T` is a common basis: `|T| = r` and the summand `d(T)` is nonzero. -/
def IsCommonBasis (A P : Matrix m E K) (T : Finset E) : Prop :=
  T.card = Fintype.card m ∧ d A P T ≠ 0

/-- The pair is Pfaffian: all common bases have one value of `d`.  With no common
basis this holds vacuously. -/
def IsPfaffian (A P : Matrix m E K) : Prop :=
  ∀ T T', IsCommonBasis A P T → IsCommonBasis A P T' → d A P T = d A P T'

/-- The paper's phrasing: there is one value `c ≠ 0` taken by all common bases. -/
theorem isPfaffian_iff_exists (A P : Matrix m E K) :
    IsPfaffian A P ↔ ∃ c : K, c ≠ 0 ∧ ∀ T, IsCommonBasis A P T → d A P T = c := by
  constructor
  · intro h
    by_cases hT : ∃ T, IsCommonBasis A P T
    · obtain ⟨T₀, hT₀⟩ := hT
      exact ⟨d A P T₀, hT₀.2, fun T hT => h T T₀ hT hT₀⟩
    · push Not at hT
      exact ⟨1, one_ne_zero, fun T h => absurd h (hT T)⟩
  · rintro ⟨c, -, hc⟩ T T' hT hT'
    rw [hc T hT, hc T' hT']

/-- Multiply column `e` of `A` by `ε e`. -/
def signCols (A : Matrix m E K) (ε : E → K) : Matrix m E K :=
  Matrix.of fun i e => A i e * ε e

/-- A signing: every column sign is `1` or `-1`. -/
def IsSigning (ε : E → K) : Prop := ∀ e, ε e = 1 ∨ ε e = -1

/-- The pair is signable: some signing of the columns of `A` makes it Pfaffian. -/
def IsSignable (A P : Matrix m E K) : Prop :=
  ∃ ε : E → K, IsSigning ε ∧ IsPfaffian (signCols A ε) P

theorem dSel_signCols (A P : Matrix m E K) (ε : E → K) (σ : m → E) :
    dSel (signCols A ε) P σ = (∏ i, ε (σ i)) * dSel A P σ := by
  unfold dSel
  have : (signCols A ε).submatrix id σ =
      Matrix.of fun i j => ε (σ j) * (A.submatrix id σ) i j := by
    ext i j; simp [signCols, mul_comm]
  rw [this, det_mul_row (fun j => ε (σ j)) (A.submatrix id σ), mul_assoc]

/-- Effect of a signing on `d(T)`. -/
theorem d_signCols (A P : Matrix m E K) (ε : E → K) (T : Finset E) :
    d (signCols A ε) P T = (∏ e ∈ T, ε e) * d A P T := by
  by_cases h : T.card = Fintype.card m
  · simp only [d, h, ↓reduceDIte]
    rw [dSel_signCols]
    congr 1
    rw [← Finset.prod_coe_sort T ε]
    exact Fintype.prod_equiv (colEquiv T h) _ _ (fun _ => rfl)
  · simp [d, h]

theorem prod_signing_sq {ε : E → K} (hε : IsSigning ε) (T : Finset E) :
    (∏ e ∈ T, ε e) * (∏ e ∈ T, ε e) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun e _ => by rcases hε e with h | h <;> simp [h]

theorem prod_signing_ne_zero {ε : E → K} (hε : IsSigning ε) (T : Finset E) :
    (∏ e ∈ T, ε e) ≠ 0 := by
  intro h0
  have := prod_signing_sq hε T
  rw [h0, zero_mul] at this
  exact zero_ne_one this

/-- A signing does not change the set of common bases. -/
theorem isCommonBasis_signCols {A P : Matrix m E K} {ε : E → K} (hε : IsSigning ε)
    (T : Finset E) : IsCommonBasis (signCols A ε) P T ↔ IsCommonBasis A P T := by
  unfold IsCommonBasis
  rw [d_signCols]
  simp [prod_signing_ne_zero hε T]

theorem isSigning_one : IsSigning (fun _ : E => (1 : K)) := fun _ => Or.inl rfl

theorem signCols_one (A : Matrix m E K) : signCols A (fun _ => 1) = A := by
  ext i e; simp [signCols]

/-- A Pfaffian pair is signable (all-positive signing). -/
theorem IsPfaffian.isSignable {A P : Matrix m E K} (h : IsPfaffian A P) : IsSignable A P :=
  ⟨fun _ => 1, isSigning_one, by rwa [signCols_one]⟩

/-- Signs on both matrices can be combined on the first. -/
theorem d_signCols_both (A P : Matrix m E K) (ε δ : E → K) (T : Finset E) :
    d (signCols A ε) (signCols P δ) T = d (signCols A (fun e => ε e * δ e)) P T := by
  by_cases h : T.card = Fintype.card m
  · simp only [d, h, ↓reduceDIte, dSel]
    set σ : m → E := fun i => (colEquiv T h i : E)
    have h1 : (signCols A ε).submatrix id σ =
        Matrix.of fun i j => ε (σ j) * (A.submatrix id σ) i j := by
      ext i j; simp [signCols, mul_comm]
    have h2 : (signCols P δ).submatrix id σ =
        Matrix.of fun i j => δ (σ j) * (P.submatrix id σ) i j := by
      ext i j; simp [signCols, mul_comm]
    have h3 : (signCols A (fun e => ε e * δ e)).submatrix id σ =
        Matrix.of fun i j => (ε (σ j) * δ (σ j)) * (A.submatrix id σ) i j := by
      ext i j; simp [signCols, mul_comm]
    rw [h1, h2, h3, det_mul_row (fun j => ε (σ j)) (A.submatrix id σ),
      det_mul_row (fun j => δ (σ j)) (P.submatrix id σ),
      det_mul_row (fun j => ε (σ j) * δ (σ j)) (A.submatrix id σ), Finset.prod_mul_distrib]
    ring
  · simp [d, h]

/-- Signing both matrices is no more general than signing the first. -/
theorem isPfaffian_signCols_both {A P : Matrix m E K} (ε δ : E → K) :
    IsPfaffian (signCols A ε) (signCols P δ) ↔ IsPfaffian (signCols A (fun e => ε e * δ e)) P := by
  unfold IsPfaffian IsCommonBasis
  simp only [d_signCols_both]

/-- Non-Pfaffian is certified by two common bases with unequal products. -/
theorem not_isPfaffian_iff (A P : Matrix m E K) :
    ¬ IsPfaffian A P ↔ ∃ T T', IsCommonBasis A P T ∧ IsCommonBasis A P T' ∧ d A P T ≠ d A P T' := by
  unfold IsPfaffian
  push Not
  rfl

/-- A pair with fewer than two common bases passes both tests. -/
theorem isPfaffian_of_subsingleton (A P : Matrix m E K)
    (h : ∀ T T', IsCommonBasis A P T → IsCommonBasis A P T' → T = T') : IsPfaffian A P := by
  intro T T' hT hT'
  rw [h T T' hT hT']

/-- The literal definition of the paper: rows `Fin r`, columns of `T` in the order of `E`. -/
theorem d_eq_ordered [LinearOrder E] {r : ℕ} (A P : Matrix (Fin r) E K) (T : Finset E)
    (h : T.card = r) :
    d A P T = (A.submatrix id (fun i => T.orderEmbOfFin h i)).det *
      (P.submatrix id (fun i => T.orderEmbOfFin h i)).det := by
  apply d_eq_dSel
  · exact (T.orderEmbOfFin h).injective
  · ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem T h i
    · intro he
      have := Finset.range_orderEmbOfFin T h
      have he' : e ∈ Set.range (T.orderEmbOfFin h) := by rw [this]; exact he
      exact he'

end Pfaffian
