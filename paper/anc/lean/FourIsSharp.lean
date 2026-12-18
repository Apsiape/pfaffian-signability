import Pfaffian.Main

/-!
# The least obstruction has four common bases

The upper bound comes from the two independent switches. The lower bound
uses agreement up to sign on the constructed pair.
-/
namespace Pfaffian.Instance
variable {V : Type} [DecidableEq V] [Fintype V] (I : Instance V)

/-- No signing makes the products constant on this family of common bases. -/
def Obstruction (F : Finset (Finset (I.Node × Bool))) : Prop :=
  (∀ T ∈ F, IsCommonBasis (I.A ℚ) (I.P ℚ) T) ∧
  ∀ ε, IsSigning ε → ∃ T ∈ F, ∃ U ∈ F,
    d (signCols (I.A ℚ) ε) (I.P ℚ) T ≠ d (signCols (I.A ℚ) ε) (I.P ℚ) U

theorem four_is_sharp (h : ¬ IsSignable (I.A ℚ) (I.P ℚ)) :
    (∃ F, I.Obstruction F ∧ F.card = 4) ∧
    ∀ F, I.Obstruction F → 4 ≤ F.card := by
  constructor
  · have link : I.HasLinkage := theorem1_signable.mpr h
    obtain ⟨T, hT, hd⟩ := (lemma5 (K := ℚ)).mpr link
    obtain ⟨F, hcard, _, common, witness⟩ := four_common_bases hT hd
    exact ⟨F, ⟨common, witness⟩, hcard⟩
  · rintro F ⟨common, witness⟩
    by_contra hsmall
    have small : F.card ≤ 3 := by omega
    have mag : ∀ T ∈ F, ∀ U ∈ F, d (I.A ℚ) (I.P ℚ) T = d (I.A ℚ) (I.P ℚ) U ∨
        d (I.A ℚ) (I.P ℚ) T = -d (I.A ℚ) (I.P ℚ) U := by
      intro T hT U hU
      rcases d_eq_one_or_neg_one (common T hT) with h₁ | h₁ <;>
        rcases d_eq_one_or_neg_one (common U hU) with h₂ | h₂ <;> simp [h₁, h₂]
    obtain ⟨ε, he, eq⟩ := signable_of_card_le_three F small common mag
    obtain ⟨T, hT, U, hU, ne⟩ := witness ε he
    exact ne (eq T hT U hU)

#print axioms four_is_sharp
end Pfaffian.Instance
