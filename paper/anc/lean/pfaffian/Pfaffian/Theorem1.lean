import Pfaffian.FourBases

/-!
# Theorem 1: the reduction

For the pair `(A, P)` constructed from a two-linkage instance:

* the instance has a two-linkage iff the pair is not Pfaffian (`theorem1_pfaffian`);
* the instance has a two-linkage iff the pair is not signable (`theorem1_signable`);
* on every signable constructed pair the all-positive signing works (`signable_iff_pfaffian`).

The NP-hardness of directed two-linkage (Fortune, Hopcroft, Wyllie) and the complexity
classes are outside the scope; the size facts of the reduction are in `theorem1_size`, and
membership (the certificate bound) is `not_isSignable_iff_certificate`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V} {K : Type*} [Field K]
  [CharZero K]

/-- Every common basis of the constructed pair has `d(T) = ±1` (Lemma 4). -/
theorem d_eq_one_or_neg_one {T : Finset (I.Node × Bool)} (hT : IsCommonBasis (I.A K) (I.P K) T) :
    d (I.A K) (I.P K) T = 1 ∨ d (I.A K) (I.P K) T = -1 := by
  obtain ⟨χ, rfl⟩ := I.exists_sel_of_isCommonBasis hT
  rw [d_Tsel]
  have hd : (I.M K χ).det ≠ 0 := by rw [← d_Tsel]; exact hT.2
  rcases lemma4 χ hd with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **Lemma 4** in the language of common bases: every common basis `T` is a
selection whose two branches reach distinct sinks, and `d(T) = +1` for `(y, x)`, `-1` for
`(x, y)`. -/
theorem lemma4_commonBasis {T : Finset (I.Node × Bool)} (hT : IsCommonBasis (I.A K) (I.P K) T) :
    ∃ χ, T = I.Tsel χ ∧
      ((I.Reaches χ (.v I.y) I.y ∧ I.Reaches χ (.v I.x) I.x ∧ d (I.A K) (I.P K) T = 1) ∨
       (I.Reaches χ (.v I.y) I.x ∧ I.Reaches χ (.v I.x) I.y ∧ d (I.A K) (I.P K) T = -1)) := by
  obtain ⟨χ, rfl⟩ := I.exists_sel_of_isCommonBasis hT
  have hd : (I.M K χ).det ≠ 0 := by rw [← d_Tsel]; exact hT.2
  refine ⟨χ, rfl, ?_⟩
  rw [d_Tsel]
  exact lemma4 χ hd

/-- Without a linkage every common basis has product `+1`. -/
theorem d_eq_one_of_not_linkage (h : ¬ I.HasLinkage) {T : Finset (I.Node × Bool)}
    (hT : IsCommonBasis (I.A K) (I.P K) T) : d (I.A K) (I.P K) T = 1 := by
  rcases d_eq_one_or_neg_one hT with h1 | h1
  · exact h1
  · exact absurd (lemma5.1 ⟨T, hT, h1⟩) h

/-- The baseline is a common basis with `d = +1`. -/
theorem baseline_isCommonBasis :
    IsCommonBasis (I.A K) (I.P K) (I.Tsel I.baseline) ∧
      d (I.A K) (I.P K) (I.Tsel I.baseline) = 1 := by
  rw [isCommonBasis_Tsel_iff, d_Tsel, det_baseline]
  exact ⟨one_ne_zero, rfl⟩

/-- **Theorem 1, Pfaffian test**: the instance has a directed
two-linkage iff the constructed pair is not Pfaffian. -/
theorem theorem1_pfaffian : I.HasLinkage ↔ ¬ IsPfaffian (I.A K) (I.P K) := by
  constructor
  · intro h hP
    obtain ⟨T, hT, hd⟩ := (lemma5 (K := K)).2 h
    obtain ⟨hB, hBd⟩ := baseline_isCommonBasis (I := I) (K := K)
    have := hP T _ hT hB
    rw [hd, hBd] at this
    norm_num at this
  · intro hP
    by_contra h
    exact hP fun T T' hT hT' => by
      rw [d_eq_one_of_not_linkage h hT, d_eq_one_of_not_linkage h hT']

/-- **Theorem 1, signability**: the instance has a directed
two-linkage iff the constructed pair is not signable. -/
theorem theorem1_signable : I.HasLinkage ↔ ¬ IsSignable (I.A K) (I.P K) := by
  constructor
  · rintro h ⟨ε, hε, hP⟩
    obtain ⟨T, hT, hd⟩ := (lemma5 (K := K)).2 h
    obtain ⟨F, -, -, hF, hsign⟩ := four_common_bases hT hd
    obtain ⟨T₁, h₁, T₂, h₂, hne⟩ := hsign ε hε
    exact hne (hP T₁ T₂ ((isCommonBasis_signCols hε T₁).2 (hF T₁ h₁))
      ((isCommonBasis_signCols hε T₂).2 (hF T₂ h₂)))
  · intro hS
    exact (theorem1_pfaffian (K := K)).2 fun hP => hS hP.isSignable

/-- On every signable constructed pair the all-positive signing works. -/
theorem signable_iff_pfaffian : IsSignable (I.A K) (I.P K) ↔ IsPfaffian (I.A K) (I.P K) := by
  rw [← not_iff_not, ← theorem1_signable, ← theorem1_pfaffian]

/-- **Theorem 1, the shape of the reduction**: `r = |V| + |arcs| + 4`
rows, `2r` columns, `A` has entries in `{0, 1, -1}` with `+1` at the tail and `-1` at the head
of every arc (row `z` deleted), and `P = [I_r I_r]`. -/
theorem theorem1_size (K : Type*) [Field K] :
    Fintype.card I.Node = Fintype.card V + Fintype.card I.Arc + 4 ∧
    Fintype.card (I.Node × Bool) = 2 * Fintype.card I.Node ∧
    (∀ n c, I.A K n c = 0 ∨ I.A K n c = 1 ∨ I.A K n c = -1) ∧
    (∀ n c, I.P K n c = 0 ∨ I.P K n c = 1) ∧
    (∀ κ b, I.tail κ ≠ I.head κ b) ∧
    (I.P K).submatrix id I.blockCols = Matrix.fromCols (1 : Matrix I.Node I.Node K) 1 :=
  ⟨I.card_node, by rw [Fintype.card_prod, Fintype.card_bool, mul_comm], I.A_entries K,
    I.P_entries K, I.tail_ne_head, I.P_blocks K⟩

end Instance

end Pfaffian
