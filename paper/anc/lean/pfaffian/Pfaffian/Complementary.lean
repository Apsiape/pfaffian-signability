import Pfaffian.Network

/-!
# `P₀` as sign constancy of the pair `([I N], [I I])`

"Choose one column from each corresponding pair in `[I N]`.  The determinant in color order is
the principal minor indexed by the choices from `N`.  Thus `P₀` is equivalent to sign constancy
on the common bases of `([I N], [I I])`, since the empty choice gives `+1`."
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- `[I N]`, columns indexed by `ι × Bool` (`false`: identity, `true`: `N`). -/
def compA (N : Matrix ι ι K) : Matrix ι (ι × Bool) K :=
  Matrix.of fun i c => if c.2 then N i c.1 else (1 : Matrix ι ι K) i c.1

/-- `[I I]`. -/
def compP : Matrix ι (ι × Bool) K := Matrix.of fun i c => if c.1 = i then 1 else 0

/-- The choice of the columns of `N` indexed by `J` and of `I` elsewhere. -/
def compSel (J : Finset ι) : ι → ι × Bool := fun κ => (κ, decide (κ ∈ J))

theorem compSel_injective (J : Finset ι) : Function.Injective (compSel J) :=
  fun _ _ h => congrArg Prod.fst h

/-- The determinant of a choice is the principal minor `det N[J,J]`. -/
theorem d_compSel (N : Matrix ι ι K) (J : Finset ι) :
    d (compA N) compP (univ.image (compSel J)) =
      ((N.submatrix ((↑) : J → ι) ((↑) : J → ι)).det) := by
  rw [d_eq_dSel _ _ (compSel_injective J) rfl, dSel]
  have hP : (compP : Matrix ι (ι × Bool) K).submatrix id (compSel J) = 1 := by
    ext i κ; simp [compP, compSel, Matrix.one_apply, eq_comm]
  rw [hP, det_one, mul_one]
  set X := (compA N).submatrix id (compSel J)
  rw [twoBlockTriangular_det' X (· ∈ J)]
  · have h2 : (toSquareBlockProp X fun i => i ∉ J) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp, toBlock_apply, X, compA, compSel, hj, Matrix.one_apply]
    have h1 : toSquareBlockProp X (· ∈ J) = N.submatrix ((↑) : J → ι) ((↑) : J → ι) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp, toBlock_apply, X, compA, compSel, hj]
    rw [h2, det_one, mul_one, h1]
    exact det_congr_inst (ι := {i // i ∈ J}) _ _ _ _ _
  · intro i hi j hj
    simp only [X, submatrix_apply, id, compA, compSel, of_apply, hj, decide_false,
      Bool.false_eq_true, ite_false, Matrix.one_apply]
    rw [ite_eq_right]
    rintro rfl; exact hj hi

/-- Every common basis of `([I N], [I I])` is a choice `compSel J`. -/
theorem exists_compSel {N : Matrix ι ι K} {T : Finset (ι × Bool)}
    (hT : IsCommonBasis (compA N) compP T) : ∃ J, T = univ.image (compSel J) := by
  classical
  obtain ⟨hcard, hd⟩ := hT
  set τ : ι → ι × Bool := fun i => (colEquiv T hcard i : ι × Bool)
  have hτT : ∀ c, c ∈ T ↔ ∃ i, τ i = c := by
    intro c
    constructor
    · intro hc; exact ⟨(colEquiv T hcard).symm ⟨c, hc⟩, by simp [τ]⟩
    · rintro ⟨i, rfl⟩; exact (colEquiv T hcard i).2
  have hτinj : Function.Injective τ := fun i j h => (colEquiv T hcard).injective (Subtype.ext h)
  have hd' : dSel (compA N) compP τ ≠ 0 := by
    rw [← d_eq_dSel _ _ hτinj]
    · exact hd
    · ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact (hτT c).symm
  have hfst : Function.Injective (fun i => (τ i).1) := by
    intro i j hij
    by_contra hne
    apply hd'
    rw [dSel]
    apply mul_eq_zero_of_right
    apply det_zero_of_column_eq hne
    intro n
    simp only [submatrix_apply, id, compP, of_apply]
    simp only at hij
    rw [hij]
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfst)
  refine ⟨univ.filter fun κ => (τ (e.symm κ)).2 = true, ?_⟩
  ext c
  rw [hτT]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, compSel, Finset.mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(τ i).1, ?_⟩
    have : e.symm (τ i).1 = i := by apply e.injective; simp [e]
    rw [this]
    ext <;> simp
  · rintro ⟨κ, rfl⟩
    refine ⟨e.symm κ, ?_⟩
    have h1 : (τ (e.symm κ)).1 = κ := e.apply_symm_apply κ
    ext
    · exact h1
    · simp

/-- **Section 5**: `N` is a `P₀`-matrix iff every common basis of `([I N], [I I])` has
positive product, i.e. the same sign as the empty choice. -/
theorem isP0_iff_sign_constancy [LinearOrder K] [IsStrictOrderedRing K] (N : Matrix ι ι K) :
    IsP0 N ↔ ∀ T, IsCommonBasis (compA N) compP T → 0 < d (compA N) compP T := by
  constructor
  · intro hP T hT
    obtain ⟨J, rfl⟩ := exists_compSel hT
    have h := hT.2
    rw [d_compSel] at h ⊢
    exact lt_of_le_of_ne (hP J) (Ne.symm h)
  · intro h J
    by_cases h0 : (N.submatrix ((↑) : J → ι) ((↑) : J → ι)).det = 0
    · rw [h0]
    · have hT : IsCommonBasis (compA N) compP (univ.image (compSel J)) := by
        refine ⟨?_, by rw [d_compSel]; exact h0⟩
        rw [Finset.card_image_of_injective _ (compSel_injective J), Finset.card_univ]
      have := h _ hT
      rw [d_compSel] at this
      exact this.le

/-- The empty choice gives `+1`. -/
theorem d_compSel_empty (N : Matrix ι ι K) : d (compA N) compP (univ.image (compSel ∅)) = 1 := by
  rw [d_compSel]
  exact det_isEmpty

end Pfaffian
