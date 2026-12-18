import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unitriangularity with respect to a height function

If every nonzero off-diagonal entry `U i j` satisfies `h i < h j` and the diagonal is `1`,
then `det U = 1`.  This is the special case of "triangular after reordering" needed for the
block `U` in the proof of Lemma 4.
-/

open Matrix

namespace Pfaffian

theorem det_eq_one_of_height {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (U : Matrix ι ι R) (h : ι → ℕ) (hdiag : ∀ i, U i i = 1)
    (hoff : ∀ i j, i ≠ j → U i j ≠ 0 → h i < h j) : U.det = 1 := by
  have hbt : U.BlockTriangular h := by
    intro i j hji
    by_contra hne
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    have := hoff i j hij hne
    omega
  rw [hbt.det]
  apply Finset.prod_eq_one
  intro a _
  have : U.toSquareBlock h a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [toSquareBlock_def]
    simp only [Matrix.one_apply, Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · simp only [hij, ite_false]
      by_contra hne
      have := hoff i j hij hne
      omega
  rw [this, det_one]

end Pfaffian
