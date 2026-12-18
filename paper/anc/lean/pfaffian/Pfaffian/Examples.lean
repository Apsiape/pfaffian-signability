import Pfaffian.TU
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Sanity checks (non-vacuity)

* The introduction's example: `A = [I₂ J]`, `P = [I₂ I₂]` is not Pfaffian but is
  signable, so the two notions differ and neither is vacuous.
* Figure 2: the instance "disjoint routes" has a two-linkage, so by Theorem 1
  its constructed pair is neither Pfaffian nor signable; the instance "shared bottleneck" has
  none, so its constructed pair is Pfaffian.
-/

open Matrix Finset

namespace Pfaffian

section intro

/-- For two rows, `d {a, b}` is the product of two `2 × 2` determinants. -/
theorem d_pair {K E : Type*} [Field K] [Fintype E] [DecidableEq E] (A P : Matrix (Fin 2) E K)
    {a b : E} (hab : a ≠ b) :
    d A P {a, b} = (A 0 a * A 1 b - A 0 b * A 1 a) * (P 0 a * P 1 b - P 0 b * P 1 a) := by
  rw [d_eq_dSel A P (σ := ![a, b])]
  · simp [dSel, Matrix.det_fin_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · ext e; simp [Fin.exists_fin_two, eq_comm]

/-- The matrix `[I₂ J]` from the introduction. -/
def introA : Matrix (Fin 2) (Fin 4) ℚ := !![1, 0, 0, 1; 0, 1, 1, 0]

/-- The matrix `[I₂ I₂]`. -/
def introP : Matrix (Fin 2) (Fin 4) ℚ := !![1, 0, 1, 0; 0, 1, 0, 1]

theorem card_two_cases (T : Finset (Fin 4)) (h : T.card = 2) :
    T = {0, 1} ∨ T = {0, 2} ∨ T = {0, 3} ∨ T = {1, 2} ∨ T = {1, 3} ∨ T = {2, 3} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
  fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> decide

/-- The two common bases of the example contribute `+1` and `-1`. -/
theorem intro_not_pfaffian : ¬ IsPfaffian introA introP := by
  intro h
  have h01 : d introA introP {0, 1} = 1 := by
    rw [d_pair _ _ (by decide)]; simp [introA, introP]
  have h23 : d introA introP {2, 3} = -1 := by
    rw [d_pair _ _ (by decide)]; simp [introA, introP]
  have := h {0, 1} {2, 3} ⟨rfl, by rw [h01]; norm_num⟩ ⟨rfl, by rw [h23]; norm_num⟩
  rw [h01, h23] at this
  norm_num at this

/-- Negating the last column of `A` makes both contributions positive. -/
theorem intro_signable : IsSignable introA introP := by
  refine ⟨![1, 1, 1, -1], fun e => by fin_cases e <;> simp, ?_⟩
  have key : ∀ T, IsCommonBasis (signCols introA ![1, 1, 1, -1]) introP T →
      d (signCols introA ![1, 1, 1, -1]) introP T = 1 := by
    rintro T ⟨hT, hd⟩
    rcases card_two_cases T hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [d_pair _ _ (by decide)] at hd ⊢ <;>
      simp [signCols, introA, introP] at hd ⊢
  intro T T' hT hT'
  rw [key T hT, key T' hT']

end intro

section figure2

/-- Figure 2, left ("disjoint routes"): `a → x`, `b → y` on `Fin 4` with
`a, b, x, y = 0, 1, 2, 3`. -/
def routes : Instance (Fin 4) where
  a := 0
  b := 1
  x := 2
  y := 3
  h1 := ![2, 3, 0, 0]
  h2 := fun _ => none
  hab := by decide
  hax := by decide
  hay := by decide
  hbx := by decide
  hby := by decide
  hxy := by decide
  h2_ne := by intro u w h; cases h

theorem routes_hasLinkage : routes.HasLinkage := by
  refine ⟨fun i => if i = 0 then 0 else 2, 1, fun i => if i = 0 then 1 else 3, 1, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      exact ⟨by decide, by decide, Or.inl rfl⟩
    · intro i hi j hj h
      interval_cases i <;> interval_cases j <;> simp_all
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      exact ⟨by decide, by decide, Or.inl rfl⟩
    · intro i hi j hj h
      interval_cases i <;> interval_cases j <;> simp_all
  · intro i hi j hj
    interval_cases i <;> interval_cases j <;> simp

/-- With a linkage, the constructed pair is neither Pfaffian nor signable (Theorem 1). -/
example : ¬ IsPfaffian (routes.A ℚ) (routes.P ℚ) ∧ ¬ IsSignable (routes.A ℚ) (routes.P ℚ) :=
  ⟨Instance.theorem1_pfaffian.1 routes_hasLinkage, Instance.theorem1_signable.1 routes_hasLinkage⟩

/-- Figure 2, right ("shared bottleneck"): `a → w`, `b → w`, `w → x`, `w → y` on `Fin 5`
with `w = 4`. -/
def bottleneck : Instance (Fin 5) where
  a := 0
  b := 1
  x := 2
  y := 3
  h1 := ![4, 4, 0, 0, 2]
  h2 := ![none, none, none, none, some 3]
  hab := by decide
  hax := by decide
  hay := by decide
  hbx := by decide
  hby := by decide
  hxy := by decide
  h2_ne := by
    intro u w h
    fin_cases u <;> simp at h
    subst h; decide

theorem bottleneck_not_hasLinkage : ¬ bottleneck.HasLinkage := by
  rintro ⟨f, n, g, m, ⟨hf0, hfn, hfadj, -⟩, ⟨hg0, hgm, hgadj, -⟩, hdisj⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [hf0] at hfn; exact absurd hfn (by decide)
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [hg0] at hgm; exact absurd hgm (by decide)
    · exact h
  have hf1 : f 1 = 4 := by
    obtain ⟨-, -, h⟩ := hfadj 0 hn
    rw [hf0] at h
    rcases h with h | h
    · exact h
    · cases h
  have hg1 : g 1 = 4 := by
    obtain ⟨-, -, h⟩ := hgadj 0 hm
    rw [hg0] at h
    rcases h with h | h
    · exact h
    · cases h
  exact hdisj 1 hn 1 hm (hf1.trans hg1.symm)

/-- Without a linkage, the constructed pair is Pfaffian (Theorem 1). -/
example : IsPfaffian (bottleneck.A ℚ) (bottleneck.P ℚ) := by
  by_contra h
  exact bottleneck_not_hasLinkage (Instance.theorem1_pfaffian.2 h)

/-- The constructed pair of Figure 2 (right) has a common basis (the baseline), so being
Pfaffian is not vacuous there. -/
example : IsCommonBasis (bottleneck.A ℚ) (bottleneck.P ℚ) (bottleneck.Tsel bottleneck.baseline) :=
  Instance.baseline_isCommonBasis.1

end figure2

end Pfaffian
