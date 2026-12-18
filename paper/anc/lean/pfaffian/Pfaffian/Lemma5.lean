import Pfaffian.Lemma4

/-!
# Negative trees and two-linkages

`linkage_of_negative` is the paragraph "Negative trees": a tree of sign `-1`
starts its branches `z, c₁, p, a` and `z, c₂, q, b`, and suppressing subdivision vertices
gives disjoint paths `a → x`, `b → y`.  `negative_of_linkage` is the converse half of
Lemma 5.  `lemma5` is Lemma 5.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V} {K : Type*} [Field K]

/-! ### Table 1, row by row -/

theorem head_vy (b : Bool) : I.head (.v I.y) b = if b then some .c1 else some (.v I.y) := by
  simp [head]

theorem head_vx (b : Bool) : I.head (.v I.x) b = if b then some .c2 else some (.v I.x) := by
  simp [head, I.hxy]

theorem head_v_false {u : V} (hx : u ≠ I.x) (hy : u ≠ I.y) :
    I.head (.v u) false = some (.t (I.arc1 u hx hy)) := by
  simp [head, hx, hy]

theorem out2_of_eq_some {u w : V} (hx : u ≠ I.x) (hy : u ≠ I.y) (h : I.h2 u = some w) :
    I.out2 u hx hy = some (.t (I.arc2 u w hx hy h)) := by
  unfold out2
  split
  · rename_i w' hw'
    have : w' = w := Option.some.inj (hw'.symm.trans h)
    subst this; rfl
  · rename_i hn; rw [hn] at h; cases h

theorem out2_of_eq_none {u : V} (hx : u ≠ I.x) (hy : u ≠ I.y) (h : I.h2 u = none) :
    I.out2 u hx hy = none := by
  unfold out2
  split
  · rename_i w' hw'; rw [hw'] at h; cases h
  · rfl

theorem head_v_true {u : V} (hx : u ≠ I.x) (hy : u ≠ I.y) :
    I.head (.v u) true = I.out2 u hx hy := by
  simp [head, hx, hy]

/-- From an original nonsink the selected arc goes to `z` or to a subdivision vertex of one
of its out-arcs. -/
theorem next_v_cases (χ : I.Node → Bool) {u : V} (hx : u ≠ I.x) (hy : u ≠ I.y) :
    I.next χ (.v u) = none ∨ ∃ e : I.Arc, e.1.1 = u ∧ I.next χ (.v u) = some (.t e) := by
  unfold next
  cases hχ : χ (.v u)
  · exact Or.inr ⟨_, rfl, head_v_false hx hy⟩
  · rw [head_v_true hx hy]
    cases h2 : I.h2 u with
    | none => exact Or.inl (out2_of_eq_none hx hy h2)
    | some w => exact Or.inr ⟨_, rfl, out2_of_eq_some hx hy h2⟩

theorem next_t (χ : I.Node → Bool) (e : I.Arc) :
    I.next χ (.t e) = if χ (.t e) then some (.v e.1.2) else none := by
  simp [next, head]

/-! ### Reaching a sink -/

/-- The walk from `o` reaches the original vertex `s`. -/
def WReach (χ : I.Node → Bool) (o : Option I.Node) (s : V) : Prop :=
  ∃ k, I.walk χ o k = some (.v s)

theorem not_wReach_none (χ : I.Node → Bool) (s : V) : ¬ I.WReach χ none s := by
  rintro ⟨k, hk⟩; rw [walk_none] at hk; cases hk

theorem wReach_sink (χ : I.Node → Bool) {n : I.Node} (hn : I.IsSink n) {s : V}
    (h : I.WReach χ (some n) s) : n = .v s := by
  obtain ⟨k, hk⟩ := h; rw [walk_sink χ hn] at hk; exact Option.some.inj hk

theorem wReach_next (χ : I.Node → Bool) {n : I.Node} (hn : ¬ I.IsSink n) {s : V}
    (hs : s = I.x ∨ s = I.y) (h : I.WReach χ (some n) s) : I.WReach χ (I.next χ n) s := by
  obtain ⟨k, hk⟩ := h
  rcases k with _ | k
  · rw [walk_zero] at hk
    cases Option.some.inj hk
    exact absurd (by rcases hs with rfl | rfl; exacts [isSink_vx, isSink_vy]) hn
  · rw [walk_succ', step_ord χ hn] at hk; exact ⟨k, hk⟩

theorem isSink_v {s : V} (hs : s = I.x ∨ s = I.y) : I.IsSink (.v s) := by
  rcases hs with rfl | rfl; exacts [isSink_vx, isSink_vy]

theorem not_isSink_v {u : V} (hx : u ≠ I.x) (hy : u ≠ I.y) : ¬ I.IsSink (.v u) := by
  rintro (h | h) <;> simp_all

theorem not_isSink_c1 : ¬ I.IsSink .c1 := by rintro (h | h) <;> cases h
theorem not_isSink_c2 : ¬ I.IsSink .c2 := by rintro (h | h) <;> cases h
theorem not_isSink_p : ¬ I.IsSink .p := by rintro (h | h) <;> cases h
theorem not_isSink_q : ¬ I.IsSink .q := by rintro (h | h) <;> cases h
theorem not_isSink_t (e : I.Arc) : ¬ I.IsSink (.t e) := by rintro (h | h) <;> cases h

/-- Suppressing subdivision vertices: a walk from `v u` to a sink `s` yields a walk in `D`
whose vertices are visited at even times. -/
theorem extract (χ : I.Node → Bool) {s : V} (hs : s = I.x ∨ s = I.y) :
    ∀ k (u : V), I.walk χ (some (.v u)) k = some (.v s) →
      ∃ (f : ℕ → V) (n : ℕ), f 0 = u ∧ f n = s ∧ (∀ i < n, I.Adj (f i) (f (i + 1))) ∧
        ∀ i ≤ n, I.walk χ (some (.v u)) (2 * i) = some (.v (f i)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u hk
  by_cases hu : u = I.x ∨ u = I.y
  · have := wReach_sink χ (isSink_v hu) ⟨k, hk⟩
    refine ⟨fun _ => u, 0, rfl, Node.v.inj this, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    intro i _
    rw [walk_sink χ (isSink_v hu)]
  push Not at hu
  obtain ⟨hux, huy⟩ := hu
  have hns := not_isSink_v hux huy
  have hsink := isSink_v hs
  -- `k ≥ 1`
  rcases k with _ | k
  · rw [walk_zero] at hk; cases Option.some.inj hk; exact absurd hsink hns
  rw [walk_succ', step_ord χ hns] at hk
  rcases next_v_cases χ hux huy with h | ⟨e, he, h⟩
  · rw [h, walk_none] at hk; cases hk
  rw [h] at hk
  rcases k with _ | k
  · rw [walk_zero] at hk; cases Option.some.inj hk
  rw [walk_succ', step_ord χ (not_isSink_t e), next_t] at hk
  split_ifs at hk with hχ
  swap
  · rw [walk_none] at hk; cases hk
  obtain ⟨f, n, hf0, hfn, hadj, hwalk⟩ := ih k (by omega) e.1.2 hk
  refine ⟨fun i => if i = 0 then u else f (i - 1), n + 1, by simp, by simpa using hfn, ?_, ?_⟩
  · intro i hi
    rcases i with _ | i
    · simp only [zero_add, one_ne_zero, ite_false, Nat.sub_self, hf0]
      have := e.2
      rw [he] at this
      exact this
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hadj i (by omega)
  · intro i hi
    rcases i with _ | i
    · rfl
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [show 2 * (i + 1) = 1 + (1 + 2 * i) by ring, walk_add, walk_add]
      simp only [walk_succ, walk_zero, step_ord χ hns, h, step_ord χ (not_isSink_t e), next_t,
        ite_eq_left hχ]
      exact hwalk i (by omega)

/-- A periodic stretch of a walk never reaches a sink unless it is already there. -/
theorem walk_eq_of_repeat (χ : I.Node → Bool) (o : Option I.Node) {a b k : ℕ} (hab : a < b)
    (heq : I.walk χ o a = I.walk χ o b) {s : I.Node} (hs : I.IsSink s)
    (hk : I.walk χ o k = some s) : I.walk χ o a = some s := by
  have hper : ∀ t, I.walk χ o (a + t * (b - a)) = I.walk χ o a := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show a + (t + 1) * (b - a) = (a + t * (b - a)) + (b - a) by ring, walk_add, ih,
        ← walk_add, Nat.add_sub_cancel' hab.le, ← heq]
  have hnot : ¬ I.IsOrd (I.walk χ o k) := by rw [hk, isOrd_some, not_not]; exact hs
  have hle : k ≤ a + k * (b - a) := by
    have : k ≤ k * (b - a) := Nat.le_mul_of_pos_right k (by omega)
    omega
  rw [← hper k, walk_stable χ o hle hnot, hk]

/-! ### Necessity: negative trees give linkages -/

theorem path_of_wReach (χ : I.Node → Bool) {u s : V} (hs : s = I.x ∨ s = I.y)
    (h : I.WReach χ (some (.v u)) s) :
    ∃ (f : ℕ → V) (n : ℕ), I.IsPath f n u s ∧
      ∀ i ≤ n, I.walk χ (some (.v u)) (2 * i) = some (.v (f i)) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨f, n, hf0, hfn, hadj, hwalk⟩ := extract χ hs k u hk
  refine ⟨f, n, ⟨hf0, hfn, hadj, ?_⟩, hwalk⟩
  -- distinct vertices
  have key : ∀ i j, i < j → j ≤ n → f i ≠ f j := by
    intro i j hij hjn hfij
    have heq : I.walk χ (some (.v u)) (2 * i) = I.walk χ (some (.v u)) (2 * j) := by
      rw [hwalk i (by omega), hwalk j hjn, hfij]
    have := walk_eq_of_repeat χ _ (by omega : 2 * i < 2 * j) heq (isSink_v hs) hk
    rw [hwalk i (by omega)] at this
    have hfi : f i = s := Node.v.inj (Option.some.inj this)
    obtain ⟨hx, hy, -⟩ := hadj i (by omega)
    rcases hs with rfl | rfl
    · exact hx hfi
    · exact hy hfi
  intro i hi j hj hfij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hfij (key i j h hj)
  · exact h
  · exact absurd hfij.symm (key j i h hi)

/-- Determinism: once two walks meet they agree forever. -/
theorem walk_meet (χ : I.Node → Bool) (o o' : Option I.Node) {a b : ℕ}
    (h : I.walk χ o a = I.walk χ o' b) (t : ℕ) :
    I.walk χ o (a + t) = I.walk χ o' (b + t) := by
  rw [walk_add, walk_add, h]

/-- **Negative trees**: a selected tree of sign `-1` yields a two-linkage. -/
theorem linkage_of_negative [CharZero K] (χ : I.Node → Bool) (hd : (I.M K χ).det = -1) :
    I.HasLinkage := by
  have hd0 : (I.M K χ).det ≠ 0 := by rw [hd]; norm_num
  rcases lemma4 χ hd0 with ⟨-, -, h1⟩ | ⟨hyx, hxy', -⟩
  · rw [h1] at hd; norm_num at hd
  -- forced prefixes `z, c₁, p, a` and `z, c₂, q, b`
  have hsx : I.x = I.x ∨ I.x = I.y := Or.inl rfl
  have hsy : I.y = I.x ∨ I.y = I.y := Or.inr rfl
  have pre : ∀ {κ c g : I.Node} {s src : V}, (s = I.x ∨ s = I.y) → I.IsSink κ →
      (I.head κ false = some κ) → (I.head κ true = some c) → ¬ I.IsSink c →
      (∀ b, I.head c b = if b then some g else some κ) → κ ≠ .v s → ¬ I.IsSink g →
      (∀ b, I.head g b = if b then some (.v src) else none) →
      I.Reaches χ κ s → I.WReach χ (some (.v src)) s ∧
        ∀ t, I.branch χ κ (2 + t) = I.walk χ (some (.v src)) t := by
    intro κ c g s src hs hκ hf ht hc hcb hκs hg hgb hR
    have h1 : I.next χ κ = some c := by
      unfold next
      cases hχ : χ κ
      · exfalso
        obtain ⟨k, hk⟩ := hR
        unfold branch next at hk
        rw [hχ, hf, walk_sink χ hκ] at hk
        exact hκs (Option.some.inj hk)
      · exact ht
    have hR' : I.WReach χ (some c) s := by
      obtain ⟨k, hk⟩ := hR; exact ⟨k, by rw [← h1]; exact hk⟩
    have hR'' := wReach_next χ hc hs hR'
    have h2 : I.next χ c = some g := by
      unfold next at hR'' ⊢
      cases hχ : χ c
      · rw [hχ, hcb] at hR''
        exact absurd (wReach_sink χ hκ hR'') hκs
      · rw [hcb]; rfl
    rw [h2] at hR''
    have hR''' := wReach_next χ hg hs hR''
    have h3 : I.next χ g = some (.v src) := by
      unfold next at hR''' ⊢
      cases hχ : χ g
      · rw [hχ, hgb] at hR'''
        exact absurd hR''' (not_wReach_none χ s)
      · rw [hgb]; rfl
    rw [h3] at hR'''
    refine ⟨hR''', fun t => ?_⟩
    have hw2 : I.walk χ (some c) 2 = some (.v src) := by
      rw [walk_succ, walk_succ, walk_zero, step_ord χ hc, h2, step_ord χ hg, h3]
    unfold branch
    rw [h1, walk_add, hw2]
  obtain ⟨hRa, hbra⟩ := pre (κ := .v I.y) (c := .c1) (g := .p) (src := I.a) hsx isSink_vy
    (by simp [head_vy]) (by simp [head_vy]) not_isSink_c1 (fun b => by cases b <;> rfl)
    (fun h => I.hxy (Node.v.inj h).symm) not_isSink_p (fun b => by cases b <;> rfl) hyx
  obtain ⟨hRb, hbrb⟩ := pre (κ := .v I.x) (c := .c2) (g := .q) (src := I.b) hsy isSink_vx
    (by simp [head_vx]) (by simp [head_vx]) not_isSink_c2 (fun b => by cases b <;> rfl)
    (fun h => I.hxy (Node.v.inj h)) not_isSink_q (fun b => by cases b <;> rfl) hxy'
  obtain ⟨f, n, hf, hfw⟩ := path_of_wReach χ hsx hRa
  obtain ⟨g, m, hg, hgw⟩ := path_of_wReach χ hsy hRb
  refine ⟨f, n, g, m, hf, hg, ?_⟩
  -- disjointness: meeting branches would end at the same sink
  intro i hi j hj hfg
  obtain ⟨k₁, hk₁⟩ := hyx
  obtain ⟨k₂, hk₂⟩ := hxy'
  have hmeet : I.branch χ (.v I.y) (2 + 2 * i) = I.branch χ (.v I.x) (2 + 2 * j) := by
    rw [hbra, hbrb, hfw i hi, hgw j hj, hfg]
  have e1 : I.branch χ (.v I.y) (2 + 2 * i + (k₁ + k₂)) = some (.v I.x) := by
    unfold branch at hk₁ ⊢
    rw [walk_stable χ _ (j := k₁) (by omega) (by rw [hk₁, isOrd_some, not_not]; exact isSink_vx),
      hk₁]
  have e2 : I.branch χ (.v I.x) (2 + 2 * j + (k₁ + k₂)) = some (.v I.y) := by
    unfold branch at hk₂ ⊢
    rw [walk_stable χ _ (j := k₂) (by omega) (by rw [hk₂, isOrd_some, not_not]; exact isSink_vy),
      hk₂]
  have := walk_meet χ _ _ hmeet (k₁ + k₂)
  unfold branch at e1 e2
  rw [e1, e2] at this
  exact I.hxy (Node.v.inj (Option.some.inj this))

end Instance

end Pfaffian
