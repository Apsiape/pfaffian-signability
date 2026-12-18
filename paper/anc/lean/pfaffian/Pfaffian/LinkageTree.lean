import Pfaffian.Lemma5

/-!
# Lemma 5, sufficiency: a two-linkage gives a negative tree

Given disjoint paths `a → x` and `b → y`, prepend `z, c₁, p, a` and `z, c₂, q, b`, replace each
used arc `e = uw` by `u, t_e, w`, and use the baseline elsewhere.  `linkSel` is this
selection; `negative_of_linkage` shows its determinant is `-1`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V} {K : Type*} [Field K]

/-- `u → w` is an arc used by one of the two paths. -/
def UsedArc (f : ℕ → V) (n : ℕ) (g : ℕ → V) (m : ℕ) (u w : V) : Prop :=
  (∃ i < n, f i = u ∧ f (i + 1) = w) ∨ (∃ j < m, g j = u ∧ g (j + 1) = w)

variable (I) in
open Classical in
/-- The selection of the proof of Lemma 5. -/
noncomputable def linkSel (f : ℕ → V) (n : ℕ) (g : ℕ → V) (m : ℕ) : I.Node → Bool
  | .c1 => true
  | .c2 => true
  | .p => true
  | .q => true
  | .v u => if u = I.x ∨ u = I.y then true
      else decide (∃ w, I.h2 u = some w ∧ UsedArc f n g m u w)
  | .t e => decide (UsedArc f n g m e.1.1 e.1.2)

theorem walk_c1_one (f : ℕ → V) (n : ℕ) (g : ℕ → V) (m : ℕ) : I.walk (I.linkSel f n g m) (some .c1) 1 = some .p := by
  rw [walk_succ, walk_zero, step_ord _ not_isSink_c1]; rfl

theorem walk_c2_one (f : ℕ → V) (n : ℕ) (g : ℕ → V) (m : ℕ) : I.walk (I.linkSel f n g m) (some .c2) 1 = some .q := by
  rw [walk_succ, walk_zero, step_ord _ not_isSink_c2]; rfl

theorem walk_p_one (f : ℕ → V) (n : ℕ) (g : ℕ → V) (m : ℕ) : I.walk (I.linkSel f n g m) (some .p) 1 = some (.v I.a) := by
  rw [walk_succ, walk_zero, step_ord _ not_isSink_p]; rfl

theorem walk_q_one (f : ℕ → V) (n : ℕ) (g : ℕ → V) (m : ℕ) : I.walk (I.linkSel f n g m) (some .q) 1 = some (.v I.b) := by
  rw [walk_succ, walk_zero, step_ord _ not_isSink_q]; rfl

section
variable {f : ℕ → V} {n : ℕ} {g : ℕ → V} {m : ℕ}
  (hf : I.IsPath f n I.a I.x) (hg : I.IsPath g m I.b I.y)
  (hdisj : ∀ i ≤ n, ∀ j ≤ m, f i ≠ g j)

include hf hg hdisj

theorem usedArc_unique {u w w' : V} (h : UsedArc f n g m u w) (h' : UsedArc f n g m u w') :
    w = w' := by
  rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ <;>
    rcases h' with ⟨i', hi', hu, rfl⟩ | ⟨j', hj', hu, rfl⟩
  · rw [hf.2.2.2 i (by omega) i' (by omega) hu.symm]
  · exact absurd hu.symm (hdisj i (by omega) j' (by omega))
  · exact absurd hu (hdisj i' (by omega) j (by omega))
  · rw [hg.2.2.2 j (by omega) j' (by omega) hu.symm]

/-- Along a used arc the selection goes `u, t_e, w`. -/
theorem walk_two_of_used {u w : V} (hadj : I.Adj u w) (hused : UsedArc f n g m u w) :
    I.walk (I.linkSel f n g m) (some (.v u)) 2 = some (.v w) := by
  classical
  have ⟨hux, huy, hw⟩ := hadj
  have hns := not_isSink_v hux huy
  set χ := I.linkSel f n g m
  let e : I.Arc := I.mkArc u w hadj
  have hnext : I.next χ (.v u) = some (.t e) := by
    by_cases h2 : I.h2 u = some w
    · have hχ : χ (.v u) = true := by
        simp only [χ, linkSel, hux, huy, or_self, ite_false, decide_eq_true_eq]
        exact ⟨w, h2, hused⟩
      unfold next
      rw [hχ, head_v_true hux huy, out2_of_eq_some hux huy h2]
      rfl
    · have hw1 : w = I.h1 u := hw.resolve_right h2
      have hχ : χ (.v u) = false := by
        simp only [χ, linkSel, hux, huy, or_self, ite_false, decide_eq_false_iff_not]
        rintro ⟨w', hw', hu'⟩
        rw [usedArc_unique hf hg hdisj hu' hused] at hw'
        exact h2 hw'
      unfold next
      rw [hχ, head_v_false hux huy]
      congr 2
      exact Subtype.ext (by simp [arc1, mkArc, e, hw1])
  have hχt : χ (.t e) = true := by
    simp only [χ, linkSel, decide_eq_true_eq]; exact hused
  rw [walk_succ, walk_succ, walk_zero, step_ord χ hns, hnext, step_ord χ (not_isSink_t e),
    next_t, ite_eq_left hχt]
  rfl

/-- Following a path to its end. -/
theorem walk_path_end {F : ℕ → V} {N : ℕ} {s : V}
    (hadj : ∀ i < N, I.Adj (F i) (F (i + 1)))
    (hused : ∀ i < N, UsedArc f n g m (F i) (F (i + 1))) (hend : F N = s) :
    ∀ t i, i + t = N → I.walk (I.linkSel f n g m) (some (.v (F i))) (2 * t) = some (.v s) := by
  intro t
  induction t with
  | zero => intro i hi; simp only [add_zero] at hi; subst hi; rw [hend]; rfl
  | succ t ih =>
    intro i hi
    rw [show 2 * (t + 1) = 2 + 2 * t by ring, walk_add,
      walk_two_of_used hf hg hdisj (hadj i (by omega)) (hused i (by omega))]
    exact ih (i + 1) (by omega)

theorem walk_f_end (i : ℕ) (hi : i ≤ n) :
    I.walk (I.linkSel f n g m) (some (.v (f i))) (2 * (n - i)) = some (.v I.x) :=
  walk_path_end hf hg hdisj hf.2.2.1 (fun i hi => Or.inl ⟨i, hi, rfl, rfl⟩) hf.2.1 _ _
    (by omega)

theorem walk_g_end (j : ℕ) (hj : j ≤ m) :
    I.walk (I.linkSel f n g m) (some (.v (g j))) (2 * (m - j)) = some (.v I.y) :=
  walk_path_end hf hg hdisj hg.2.2.1 (fun j hj => Or.inr ⟨j, hj, rfl, rfl⟩) hg.2.1 _ _
    (by omega)

theorem walk_p : I.walk (I.linkSel f n g m) (some .p) (1 + 2 * n) = some (.v I.x) := by
  rw [walk_add, walk_p_one, ← hf.1]
  simpa using walk_f_end hf hg hdisj 0 (Nat.zero_le _)

theorem walk_q : I.walk (I.linkSel f n g m) (some .q) (1 + 2 * m) = some (.v I.y) := by
  rw [walk_add, walk_q_one, ← hg.1]
  simpa using walk_g_end hf hg hdisj 0 (Nat.zero_le _)

theorem walk_c1 : I.walk (I.linkSel f n g m) (some .c1) (1 + (1 + 2 * n)) = some (.v I.x) := by
  rw [walk_add, walk_c1_one, walk_p hf hg hdisj]

theorem walk_c2 : I.walk (I.linkSel f n g m) (some .c2) (1 + (1 + 2 * m)) = some (.v I.y) := by
  rw [walk_add, walk_c2_one, walk_q hf hg hdisj]

/-- A vertex on a path, or a used subdivision, reaches a sink. -/
theorem walk_of_used_head {u w : V} (h : UsedArc f n g m u w) :
    ∃ k, ¬ I.IsOrd (I.walk (I.linkSel f n g m) (some (.v w)) k) := by
  rcases h with ⟨i, hi, -, rfl⟩ | ⟨j, hj, -, rfl⟩
  · refine ⟨2 * (n - (i + 1)), ?_⟩
    rw [walk_f_end hf hg hdisj (i + 1) (by omega), isOrd_some, not_not]; exact isSink_vx
  · refine ⟨2 * (m - (j + 1)), ?_⟩
    rw [walk_g_end hf hg hdisj (j + 1) (by omega), isOrd_some, not_not]; exact isSink_vy

/-- Every vertex is connected to `z`: no closed walk of ordinary vertices. -/
theorem acyclic_linkSel : ∀ nd, ¬ I.IsSink nd →
    ∃ k, ¬ I.IsOrd (I.walk (I.linkSel f n g m) (some nd) k) := by
  classical
  have hx : ¬ I.IsOrd (some (.v I.x)) := by rw [isOrd_some, not_not]; exact isSink_vx
  have hy : ¬ I.IsOrd (some (.v I.y)) := by rw [isOrd_some, not_not]; exact isSink_vy
  intro nd hnd
  cases nd with
  | c1 => exact ⟨_, by rw [walk_c1 hf hg hdisj]; exact hx⟩
  | c2 => exact ⟨_, by rw [walk_c2 hf hg hdisj]; exact hy⟩
  | p => exact ⟨_, by rw [walk_p hf hg hdisj]; exact hx⟩
  | q => exact ⟨_, by rw [walk_q hf hg hdisj]; exact hy⟩
  | t e =>
    by_cases hu : UsedArc f n g m e.1.1 e.1.2
    · obtain ⟨k, hk⟩ := walk_of_used_head hf hg hdisj hu
      refine ⟨1 + k, ?_⟩
      rw [walk_add, walk_succ, walk_zero, step_ord _ (not_isSink_t e), next_t]
      have : I.linkSel f n g m (.t e) = true := by
        simp only [linkSel, decide_eq_true_eq]; exact hu
      rw [ite_eq_left this]; exact hk
    · refine ⟨1, ?_⟩
      rw [walk_succ, walk_zero, step_ord _ (not_isSink_t e), next_t]
      have : I.linkSel f n g m (.t e) = false := by
        simp only [linkSel, decide_eq_false_iff_not]; exact hu
      rw [ite_eq_right (by simp [this])]
      exact not_isOrd_none
  | v u =>
    have hux : u ≠ I.x := fun h => hnd (Or.inl (by rw [h]))
    have huy : u ≠ I.y := fun h => hnd (Or.inr (by rw [h]))
    by_cases hon : ∃ w, UsedArc f n g m u w
    · obtain ⟨w, hw⟩ := hon
      have hadj : I.Adj u w := by
        rcases hw with ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
        · exact hf.2.2.1 i hi
        · exact hg.2.2.1 j hj
      obtain ⟨k, hk⟩ := walk_of_used_head hf hg hdisj hw
      exact ⟨2 + k, by rw [walk_add, walk_two_of_used hf hg hdisj hadj hw]; exact hk⟩
    · push Not at hon
      refine ⟨2, ?_⟩
      have hχ : I.linkSel f n g m (.v u) = false := by
        simp only [linkSel, hux, huy, or_self, ite_false, decide_eq_false_iff_not]
        rintro ⟨w, -, hw⟩; exact hon w hw
      have hχt : I.linkSel f n g m (.t (I.arc1 u hux huy)) = false := by
        simp only [linkSel, decide_eq_false_iff_not]; exact hon _
      rw [walk_succ, walk_succ, walk_zero, step_ord _ (not_isSink_v hux huy)]
      unfold next
      rw [hχ, head_v_false hux huy, step_ord _ (not_isSink_t _), next_t, ite_eq_right (by simp [hχt])]
      exact not_isOrd_none

theorem reaches_linkSel_y : I.Reaches (I.linkSel f n g m) (.v I.y) I.x := by
  refine ⟨1 + (1 + 2 * n), ?_⟩
  unfold branch
  have : I.next (I.linkSel f n g m) (.v I.y) = some .c1 := by
    simp [next, linkSel, head_vy]
  rw [this, walk_c1 hf hg hdisj]

theorem reaches_linkSel_x : I.Reaches (I.linkSel f n g m) (.v I.x) I.y := by
  refine ⟨1 + (1 + 2 * m), ?_⟩
  unfold branch
  have : I.next (I.linkSel f n g m) (.v I.x) = some .c2 := by
    simp [next, linkSel, head_vx]
  rw [this, walk_c2 hf hg hdisj]

/-- The selection of the proof of Lemma 5 is a tree with pairing `(x, y)`, hence of sign `-1`. -/
theorem det_linkSel : (I.M K (I.linkSel f n g m)).det = -1 := by
  rw [det_of_reaches _ (acyclic_linkSel hf hg hdisj) (reaches_linkSel_y hf hg hdisj)
    (reaches_linkSel_x hf hg hdisj) (Or.inl rfl) (Or.inr rfl) I.hxy, ite_eq_right I.hxy]

end

/-- Lemma 5, sufficiency. -/
theorem negative_of_linkage (h : I.HasLinkage) : ∃ χ, (I.M K χ).det = -1 := by
  obtain ⟨f, n, g, m, hf, hg, hdisj⟩ := h
  exact ⟨_, det_linkSel hf hg hdisj⟩

/-- **Lemma 5**: there is a negative tree (a common basis with `d(T) = -1`)
if and only if the instance has a directed two-linkage. -/
theorem lemma5 [CharZero K] :
    (∃ T, IsCommonBasis (I.A K) (I.P K) T ∧ d (I.A K) (I.P K) T = -1) ↔ I.HasLinkage := by
  constructor
  · rintro ⟨T, hT, hd⟩
    obtain ⟨χ, rfl⟩ := I.exists_sel_of_isCommonBasis hT
    rw [d_Tsel] at hd
    exact linkage_of_negative χ hd
  · intro h
    obtain ⟨χ, hχ⟩ := negative_of_linkage (K := K) h
    refine ⟨I.Tsel χ, (I.isCommonBasis_Tsel_iff K χ).2 (by rw [hχ]; norm_num), ?_⟩
    rw [d_Tsel, hχ]

end Instance

end Pfaffian
