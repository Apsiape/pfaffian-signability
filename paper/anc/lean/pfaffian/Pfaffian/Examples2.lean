import Pfaffian.Examples
import Pfaffian.Network
import Pfaffian.TwoNonzeros

/-!
# Sanity checks for Section 5

The instance of Figure 2 (left) is loopless; its network matrix has unit diagonal, at most three
nonzeros per column and a negative principal minor, so the threshold "three" of Theorem 2 is
attained.  For Figure 2 (right) the network matrix is `P₀`.  A small matrix with two nonzeros
per column shows the hypotheses of the two-nonzero theorem are satisfiable.
-/

open Matrix

namespace Pfaffian

theorem routes_loopless : routes.Loopless := by
  intro u h
  obtain ⟨hx, hy, h⟩ := h
  fin_cases u <;> simp_all [routes]

example : (∀ κ, routes.N ℚ κ κ = 1) ∧
    (∀ κ, ∃ S : Finset routes.Node, S.card ≤ 3 ∧ ∀ n ∉ S, routes.N ℚ n κ = 0) ∧
    ¬ IsP0 (routes.N ℚ) :=
  ⟨Instance.N_diag routes_loopless, Instance.N_support,
    fun h => Instance.theorem2.1 h routes_hasLinkage⟩

example : IsP0 (bottleneck.N ℚ) := Instance.theorem2.2 bottleneck_not_hasLinkage

/-- A `2 × 2` matrix with two nonzeros per column (determinant `2`). -/
example : IsP0 (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℚ) := by
  apply isP0_of_two_nonzeros
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro j; exact ⟨Finset.univ, by simp, fun r hr => absurd (Finset.mem_univ r) hr⟩

end Pfaffian
