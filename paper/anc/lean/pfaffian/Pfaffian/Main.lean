import Pfaffian.NetworkTU
import Pfaffian.TwoNonzeros
import Pfaffian.Certificate

/-!
# The two theorems, packaged

`theorem1` and `theorem2` collect, for a normalized two-linkage instance, the statements proved
in the other files: correctness of the reductions and the explicit shape of the constructed
matrices.  NP-hardness of directed two-linkage and complexity classes are outside the scope;
the membership side of Theorem 1 is the certificate bound `not_isSignable_iff_certificate`
(Proposition 3), and that of Theorem 2 is a negative principal minor.
-/

open Matrix

namespace Pfaffian

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Theorem 1**: for the constructed pair `(A, P)` (a reduced directed incidence
matrix and `P = [I_r I_r]`, both totally unimodular, `r = |V| + |arcs| + 4`), the instance has a
directed two-linkage iff the pair is not Pfaffian, iff it is not signable. -/
theorem theorem1 {K : Type*} [Field K] [CharZero K] (I : Instance V) :
    (I.HasLinkage ↔ ¬ IsPfaffian (I.A K) (I.P K)) ∧
    (I.HasLinkage ↔ ¬ IsSignable (I.A K) (I.P K)) ∧
    Fintype.card I.Node = Fintype.card V + Fintype.card I.Arc + 4 ∧
    (∀ n c, I.A K n c = 0 ∨ I.A K n c = 1 ∨ I.A K n c = -1) ∧
    (I.P K).submatrix id I.blockCols = Matrix.fromCols (1 : Matrix I.Node I.Node K) 1 ∧
    (I.A K).IsTotallyUnimodular ∧ (I.P K).IsTotallyUnimodular :=
  ⟨Instance.theorem1_pfaffian, Instance.theorem1_signable, I.card_node, I.A_entries K,
    I.P_blocks K, I.A_isTotallyUnimodular, I.P_isTotallyUnimodular⟩

/-- **Theorem 2**, hardness part: for a loopless instance the network matrix
`N = B⁻¹ C` (with `B` the reduced incidence matrix of the baseline spanning tree, `det B = 1`)
has diagonal one, at most three nonzeros per column, is totally unimodular, and is `P₀` iff the
instance has no directed two-linkage. -/
theorem theorem2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (I : Instance V)
    (hloop : I.Loopless) :
    I.N K = (I.B K)⁻¹ * I.C K ∧ (I.B K).det = 1 ∧ (∀ κ, I.N K κ κ = 1) ∧
    (∀ κ, ∃ S : Finset I.Node, S.card ≤ 3 ∧ ∀ n ∉ S, I.N K n κ = 0) ∧
    (I.N K).IsTotallyUnimodular ∧ (IsP0 (I.N K) ↔ ¬ I.HasLinkage) :=
  ⟨Instance.N_eq, Instance.det_B I, Instance.N_diag hloop, Instance.N_support,
    Instance.N_isTotallyUnimodular, Instance.theorem2⟩

/-- **Theorem 2**, the other half: with at most two nonzeros per column (including the
diagonal one), every `{0, ±1}` matrix is `P₀`. -/
theorem theorem2_two {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (N : Matrix ι ι K) (hdiag : ∀ i, N i i = 1)
    (hent : ∀ i j, N i j = 0 ∨ N i j = 1 ∨ N i j = -1)
    (hcol : ∀ j, ∃ S : Finset ι, S.card ≤ 2 ∧ ∀ r ∉ S, N r j = 0) : IsP0 N :=
  isP0_of_two_nonzeros N hdiag hent hcol

end Pfaffian
