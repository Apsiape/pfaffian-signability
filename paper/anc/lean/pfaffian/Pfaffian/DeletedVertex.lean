import Pfaffian.Lemma4

/-!
# Changing the deleted vertex or the orderings

"Changing the vertex deleted or either ordering can only flip all tree signs together, by the
zero sum of the incidence rows and the determinant permutation rule."

We keep the full incidence matrix of a selection (with the row of `z`).  Deleting the row of
an original vertex `w` instead of `z` (and putting the row of `z` in its place) multiplies the
determinant of every selection by the same sign `-1`; permuting rows or columns multiplies it
by the sign of the permutations, again independently of the selection.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] (I : Instance V) (K : Type*) [Field K]

/-- The full incidence matrix of the selected arcs, including the row of `z` (`none`). -/
def Mfull (χ : I.Node → Bool) : Matrix (Option I.Node) I.Node K :=
  Matrix.of fun o κ => (if I.tail κ = o then 1 else 0) - (if I.next χ κ = o then 1 else 0)

/-- Delete the row of `w` instead of `z`; the row of `z` takes the index of `w`. -/
def Mdel (w : I.Node) (χ : I.Node → Bool) : Matrix I.Node I.Node K :=
  (I.Mfull K χ).submatrix (fun n => if n = w then none else some n) id

variable {I K}

/-- The incidence rows sum to zero. -/
theorem Mfull_none (χ : I.Node → Bool) (κ : I.Node) :
    I.Mfull K χ none κ = -∑ n, I.M K χ n κ := by
  have h : ∑ o : Option I.Node, I.Mfull K χ o κ = 0 := by
    simp only [Mfull, of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, sub_self]
  rw [Fintype.sum_option] at h
  have : ∀ n, I.Mfull K χ (some n) κ = I.M K χ n κ := fun n => rfl
  simp only [this] at h
  linear_combination h

/-- **Section 6**: deleting another vertex row multiplies every tree sign by `-1`. -/
theorem det_Mdel (w : I.Node) (χ : I.Node → Bool) :
    (I.Mdel K w χ).det = -(I.M K χ).det := by
  have : I.Mdel K w χ = (I.M K χ).updateRow w (∑ k, (-1 : K) • (I.M K χ) k) := by
    ext n κ
    by_cases h : n = w
    · subst h
      simp only [Mdel, submatrix_apply, ite_true, id, updateRow_self, Mfull_none,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, Finset.sum_neg_distrib]
    · simp only [Mdel, submatrix_apply, h, ite_false, id, updateRow_ne h]
      rfl
  rw [this, det_updateRow_sum, smul_eq_mul, neg_one_mul]

/-- Reordering rows and columns multiplies every tree sign by the same sign. -/
theorem det_reorder (π σ : Equiv.Perm I.Node) (χ : I.Node → Bool) :
    ((I.M K χ).submatrix π σ).det =
      (Equiv.Perm.sign π : K) * (Equiv.Perm.sign σ : K) * (I.M K χ).det := by
  have : (I.M K χ).submatrix π σ = ((I.M K χ).submatrix π id).submatrix id σ := by
    ext i j; rfl
  rw [this, det_permute', det_permute]
  ring

end Instance

end Pfaffian
