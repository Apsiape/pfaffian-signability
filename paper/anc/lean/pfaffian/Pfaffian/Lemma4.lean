import Pfaffian.Walk
import Pfaffian.Height
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Lemma 4: the sign of a selected tree

`det_tree` is the determinant computation of the proof: if the selected
arcs contain no closed walk of ordinary vertices and the two branches end at the two sinks,
the selected incidence matrix has determinant `+1` for the pairing `(y, x)` and `-1` for
`(x, y)`.  `lemma4` combines it with the kernel vectors of `Walk.lean`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V} {K : Type*} [Field K]

theorem sink_cases {n : I.Node} (h : I.IsSink n) : n = .v I.x ∨ n = .v I.y := h

theorem vx_ne_vy : (Node.v I.x : I.Node) ≠ .v I.y := by
  intro h; exact I.hxy (Node.v.inj h)

theorem card_sinks : Fintype.card {n // I.IsSink n} = 2 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter I.IsSink) = {.v I.x, .v I.y} := by
    ext n; simp [IsSink]
  rw [this, Finset.card_pair vx_ne_vy]

theorem mul_apply_eq_mulVec (X Y : Matrix I.Node I.Node K) (n κ : I.Node) :
    (X * Y) n κ = (X *ᵥ fun j => Y j κ) n := by
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- The ordinary block `U` is unitriangular when no closed walk exists. -/
theorem det_ordBlock (χ : I.Node → Bool)
    (hacyc : ∀ n, ¬ I.IsSink n → ∃ k, ¬ I.IsOrd (I.walk χ (some n) k)) :
    (toSquareBlockProp (I.M K χ) fun i => ¬ I.IsSink i).det = 1 := by
  classical
  let hgt : {i // ¬ I.IsSink i} → ℕ := fun i => Nat.find (hacyc i.1 i.2)
  apply det_eq_one_of_height _ hgt
  · rintro ⟨i, hi⟩
    simp only [toSquareBlockProp, toBlock_apply, M, of_apply, tail_of_not_sink hi,
      ite_true, next_ne_self χ hi, ite_false, sub_zero]
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij hU
    simp only [toSquareBlockProp, toBlock_apply, M, of_apply, tail_of_not_sink hj] at hU
    have hij' : j ≠ i := fun h => hij (Subtype.ext h.symm)
    have hnext : I.next χ j = some i := by
      by_contra hn
      apply hU
      simp [hij', hn]
    show Nat.find (hacyc i hi) < Nat.find (hacyc j hj)
    have hspec := Nat.find_spec (hacyc j hj)
    obtain ⟨m, hm⟩ : ∃ m, Nat.find (hacyc j hj) = m + 1 := by
      rcases h0 : Nat.find (hacyc j hj) with _ | m
      · rw [h0, walk_zero, isOrd_some, not_not] at hspec
        exact absurd hspec hj
      · exact ⟨m, rfl⟩
    rw [hm, walk_succ', step_ord χ hj, hnext] at hspec
    rw [hm]
    exact Nat.lt_succ_of_le (Nat.find_min' _ hspec)

/-- **Determinant of a selected tree** (proof of Lemma 4). -/
theorem det_tree (χ : I.Node → Bool)
    (hacyc : ∀ n, ¬ I.IsSink n → ∃ k, ¬ I.IsOrd (I.walk χ (some n) k))
    {ky kx : ℕ} {σy σx : I.Node}
    (hy : I.branch χ (.v I.y) ky = some σy) (hyo : ∀ l < ky, I.IsOrd (I.branch χ (.v I.y) l))
    (hσy : I.IsSink σy)
    (hx : I.branch χ (.v I.x) kx = some σx) (hxo : ∀ l < kx, I.IsOrd (I.branch χ (.v I.x) l))
    (hσx : I.IsSink σx) (hne : σy ≠ σx) :
    (I.M K χ).det = if σy = .v I.y then 1 else -1 := by
  classical
  have hxy : (Node.v I.x : I.Node) ≠ .v I.y := vx_ne_vy
  let kk : I.Node → ℕ := fun κ => if κ = .v I.y then ky else kx
  let σ : I.Node → I.Node := fun κ => if κ = .v I.y then σy else σx
  have hdata : ∀ κ, I.IsSink κ → I.branch χ κ (kk κ) = some (σ κ) ∧
      (∀ l < kk κ, I.IsOrd (I.branch χ κ l)) ∧ I.IsSink (σ κ) := by
    intro κ hκ
    rcases sink_cases hκ with rfl | rfl
    · simp only [kk, σ, ite_eq_right hxy]; exact ⟨hx, hxo, hσx⟩
    · simp only [kk, σ, ite_eq_left rfl]; exact ⟨hy, hyo, hσy⟩
  let Q : Matrix I.Node I.Node K := Matrix.of fun n κ =>
    if I.IsSink κ then bvec K χ κ (kk κ) n else ev K (some κ) n
  -- `det Q = 1`
  have hQ : Q.det = 1 := by
    rw [twoBlockTriangular_det' Q I.IsSink]
    · have h1 : toSquareBlockProp Q I.IsSink = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        simp only [toSquareBlockProp, toBlock_apply, Q, of_apply, ite_eq_left hj,
          bvec_apply_sink χ j _ (hdata j hj).2.1 hi, Matrix.one_apply, Subtype.mk.injEq]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      have h2 : (toSquareBlockProp Q fun i => ¬ I.IsSink i) = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        simp only [toSquareBlockProp, toBlock_apply, Q, of_apply, ite_eq_right hj, ev,
          Option.some.injEq, Matrix.one_apply, Subtype.mk.injEq]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      rw [h1, h2]
      simp
    · intro i hi j hj
      simp only [Q, of_apply, ite_eq_right hj, ev, Option.some.injEq]
      rw [ite_eq_right]
      rintro rfl; exact hj hi
  -- the columns of `M Q`
  have hcol_sink : ∀ κ, I.IsSink κ → ∀ n, (I.M K χ * Q) n κ = -ev K (some (σ κ)) n := by
    intro κ hκ n
    rw [mul_apply_eq_mulVec]
    have : (fun j => Q j κ) = bvec K χ κ (kk κ) := by
      funext j; simp [Q, hκ]
    rw [this, mulVec_bvec χ hκ _ (hdata κ hκ).2.1, (hdata κ hκ).1]
    rfl
  have hcol_ord : ∀ κ, ¬ I.IsSink κ → ∀ n, (I.M K χ * Q) n κ = I.M K χ n κ := by
    intro κ hκ n
    rw [mul_apply_eq_mulVec]
    have : (fun j => Q j κ) = ev K (some κ) := by
      funext j; simp [Q, hκ]
    rw [this, mulVec_ev_some]
    simp [M, ev]
  have hdet : (I.M K χ).det = (I.M K χ * Q).det := by rw [det_mul, hQ, mul_one]
  rw [hdet, twoBlockTriangular_det (I.M K χ * Q) I.IsSink]
  swap
  · intro i hi j hj
    rw [hcol_sink j hj i]
    simp only [ev, Option.some.injEq, neg_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro rfl; exact hi (hdata j hj).2.2
  have hord : (toSquareBlockProp (I.M K χ * Q) fun i => ¬ I.IsSink i) =
      toSquareBlockProp (I.M K χ) fun i => ¬ I.IsSink i := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [toSquareBlockProp, toBlock_apply]
    exact hcol_ord j hj i
  rw [hord, det_ordBlock χ hacyc, mul_one]
  -- the 2 × 2 block `-Π`
  obtain ⟨sy, hsy⟩ : ∃ s : {n // I.IsSink n}, s.1 = .v I.y := ⟨⟨_, isSink_vy⟩, rfl⟩
  obtain ⟨sx, hsx⟩ : ∃ s : {n // I.IsSink n}, s.1 = .v I.x := ⟨⟨_, isSink_vx⟩, rfl⟩
  have hsxy : sy ≠ sx := fun h => hxy (by rw [← hsx, ← hsy, h])
  have hS : ∀ s : {n // I.IsSink n}, s = sy ∨ s = sx := by
    intro s
    rcases sink_cases s.2 with h | h
    · exact Or.inr (Subtype.ext (h.trans hsx.symm))
    · exact Or.inl (Subtype.ext (h.trans hsy.symm))
  have hσsy : σ (.v I.y) = σy := by simp [σ]
  have hσsx : σ (.v I.x) = σx := by simp [σ, hxy]
  have hblock : ∀ i j : {n // I.IsSink n},
      toSquareBlockProp (I.M K χ * Q) I.IsSink i j = -(if σ j.1 = i.1 then 1 else 0) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [toSquareBlockProp, toBlock_apply]
    rw [hcol_sink j hj i]
    simp [ev]
  by_cases hyy : σy = .v I.y
  · -- pairing `(y, x)`: the block is `-I`
    have hσx' : σx = .v I.x := by
      rcases sink_cases hσx with h | h
      · exact h
      · exact absurd (h.trans hyy.symm) hne.symm
    have : toSquareBlockProp (I.M K χ * Q) I.IsSink = -1 := by
      ext i j
      rw [hblock, Matrix.neg_apply, Matrix.one_apply]
      rcases hS i with rfl | rfl <;> rcases hS j with rfl | rfl <;>
        simp [hsy, hsx, hσsy, hσsx, hyy, hσx', hxy, hxy.symm, hsxy, hsxy.symm]
    rw [this, det_neg, det_one, card_sinks, ite_eq_left hyy]
    norm_num
  · -- pairing `(x, y)`: the block is `-(swap)`
    have hσy' : σy = .v I.x := by
      rcases sink_cases hσy with h | h
      · exact h
      · exact absurd h hyy
    have hσx' : σx = .v I.y := by
      rcases sink_cases hσx with h | h
      · exact absurd (h.trans hσy'.symm) hne.symm
      · exact h
    let π := Equiv.swap sy sx
    have : toSquareBlockProp (I.M K χ * Q) I.IsSink =
        -((1 : Matrix {n // I.IsSink n} {n // I.IsSink n} K).submatrix π id) := by
      ext i j
      rw [hblock, Matrix.neg_apply, submatrix_apply, id, Matrix.one_apply]
      rcases hS i with rfl | rfl <;> rcases hS j with rfl | rfl <;>
        simp [π, Equiv.swap_apply_left, Equiv.swap_apply_right, hsy, hsx, hσsy, hσsx, hσy',
          hσx', hxy, hxy.symm, hsxy, hsxy.symm]
    rw [this, det_neg, det_permute, det_one, card_sinks, Equiv.Perm.sign_swap hsxy, ite_eq_right hyy]
    norm_num

/-- **Lemma 4**.  In a selected tree (a common basis, i.e. nonzero
determinant) the two special arcs start branches ending at different sinks, and
`d(T) = +1` for the pairing `(y, x)`, `d(T) = -1` for `(x, y)`.  Special color 1 is indexed
by `v y` and special color 2 by `v x`. -/
theorem lemma4 [CharZero K] (χ : I.Node → Bool) (hd : (I.M K χ).det ≠ 0) :
    (I.Reaches χ (.v I.y) I.y ∧ I.Reaches χ (.v I.x) I.x ∧ (I.M K χ).det = 1) ∨
    (I.Reaches χ (.v I.y) I.x ∧ I.Reaches χ (.v I.x) I.y ∧ (I.M K χ).det = -1) := by
  have hacyc : ∀ n, ¬ I.IsSink n → ∃ k, ¬ I.IsOrd (I.walk χ (some n) k) := by
    intro n _
    rcases walk_exit_or_forever χ (some n) with h | ⟨k, hk, -⟩
    · exact absurd (det_eq_zero_of_forever χ _ h) hd
    · exact ⟨k, hk⟩
  have hbr : ∀ κ, I.IsSink κ → ∃ k σ, I.branch χ κ k = some σ ∧
      (∀ l < k, I.IsOrd (I.branch χ κ l)) ∧ I.IsSink σ := by
    intro κ hκ
    rcases walk_exit_or_forever χ (I.next χ κ) with h | ⟨k, hk, hlt⟩
    · exact absurd (det_eq_zero_of_forever χ _ h) hd
    · cases hb : I.branch χ κ k with
      | none => exact absurd (det_eq_zero_of_branch_none χ hκ k hlt hb) hd
      | some σ =>
        refine ⟨k, σ, hb, hlt, ?_⟩
        have : ¬ I.IsOrd (some σ) := by rw [← hb]; exact hk
        rwa [isOrd_some, not_not] at this
  obtain ⟨ky, σy, hy, hyo, hσy⟩ := hbr _ isSink_vy
  obtain ⟨kx, σx, hx, hxo, hσx⟩ := hbr _ isSink_vx
  have hne : σy ≠ σx := by
    rintro rfl
    exact hd (det_eq_zero_of_same_end χ isSink_vy isSink_vx vx_ne_vy.symm ky kx hyo hxo
      (hy.trans hx.symm))
  have hdet := det_tree (K := K) χ hacyc hy hyo hσy hx hxo hσx hne
  rcases sink_cases hσy with rfl | rfl
  · -- `σy = x`, so `σx = y`
    have hσx' : σx = .v I.y := by
      rcases sink_cases hσx with h | h
      · exact absurd h.symm hne
      · exact h
    subst hσx'
    right
    refine ⟨⟨ky, hy⟩, ⟨kx, hx⟩, ?_⟩
    rw [hdet, ite_eq_right vx_ne_vy]
  · have hσx' : σx = .v I.x := by
      rcases sink_cases hσx with h | h
      · exact h
      · exact absurd h.symm hne
    subst hσx'
    left
    exact ⟨⟨ky, hy⟩, ⟨kx, hx⟩, by rw [hdet, ite_eq_left rfl]⟩

/-- `det_tree` with the sinks given by `Reaches`. -/
theorem det_of_reaches (χ : I.Node → Bool)
    (hacyc : ∀ n, ¬ I.IsSink n → ∃ k, ¬ I.IsOrd (I.walk χ (some n) k)) {s₁ s₂ : V}
    (h₁ : I.Reaches χ (.v I.y) s₁) (h₂ : I.Reaches χ (.v I.x) s₂)
    (hs₁ : s₁ = I.x ∨ s₁ = I.y) (hs₂ : s₂ = I.x ∨ s₂ = I.y) (hne : s₁ ≠ s₂) :
    (I.M K χ).det = if s₁ = I.y then 1 else -1 := by
  have hsink : ∀ s, s = I.x ∨ s = I.y → I.IsSink (.v s) := by
    rintro s (rfl | rfl)
    · exact isSink_vx
    · exact isSink_vy
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  obtain ⟨ky, hy, hyo⟩ := exit_of_reach χ _ (hsink s₁ hs₁) hk₁
  obtain ⟨kx, hx, hxo⟩ := exit_of_reach χ _ (hsink s₂ hs₂) hk₂
  rw [det_tree χ hacyc hy hyo (hsink s₁ hs₁) hx hxo (hsink s₂ hs₂)
    (fun h => hne (Node.v.inj h))]
  congr 1
  apply propext
  exact ⟨Node.v.inj, fun h => h ▸ rfl⟩

end Instance

end Pfaffian
