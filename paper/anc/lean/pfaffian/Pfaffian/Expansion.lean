import Pfaffian.FourBases
import Mathlib.Logic.Relation

/-!
# The expansion property and Corollary 8

Each color touches three vertices: its tail and its two heads.  For a normalized instance
(every vertex reachable from `a` or `b`, every vertex reaching `x` or `y`, `a` reaching `x`
and `b` reaching `y`), every proper nonempty set `J` of colors touches at least
`|J| + 2` vertices.  The proof follows the three cases of the paper; the common tool is the
"first exit": a route that starts at an owner in `J` and ends outside the owners of `J` leaves
them through a vertex touched by `J`.
-/

open Matrix Finset Relation

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V}

variable (I) in
/-- Reachability in `D`. -/
def Reach (u w : V) : Prop := ReflTransGen I.Adj u w

variable (I) in
/-- The reachability part of the normalization. -/
def Normalized : Prop :=
  (∀ u, I.Reach I.a u ∨ I.Reach I.b u) ∧ (∀ u, I.Reach u I.x ∨ I.Reach u I.y) ∧
    I.Reach I.a I.x ∧ I.Reach I.b I.y

variable (I) in
/-- The three vertices touched by a color: tail and two heads (`none` is `z`). -/
def scope (κ : I.Node) : Finset (Option I.Node) := {I.tail κ, I.head κ false, I.head κ true}

variable (I) in
/-- The vertices touched by a set of colors. -/
def touched (J : Finset I.Node) : Finset (Option I.Node) := J.biUnion I.scope

theorem head_false_ne_true (κ : I.Node) : I.head κ false ≠ I.head κ true := by
  cases κ with
  | c1 => simp [head]
  | c2 => simp [head]
  | p => simp [head]
  | q => simp [head]
  | t e => simp [head]
  | v u =>
    by_cases hy : u = I.y
    · subst hy; simp [head_vy]
    · by_cases hx : u = I.x
      · subst hx; simp [head_vx]
      · rw [head_v_false hx hy, head_v_true hx hy]
        cases h2 : I.h2 u with
        | none => rw [out2_of_eq_none hx hy h2]; simp
        | some w =>
          rw [out2_of_eq_some hx hy h2]
          intro h
          have h' := congrArg Subtype.val (Node.t.inj (Option.some.inj h))
          simp only [arc1, arc2, mkArc, Prod.mk.injEq, true_and] at h'
          exact I.h2_ne u w h2 h'.symm

/-- Each color gives a ternary row: its three vertices are distinct. -/
theorem card_scope (κ : I.Node) : (I.scope κ).card = 3 := by
  rw [scope, Finset.card_insert_of_notMem, Finset.card_pair (head_false_ne_true κ)]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨I.tail_ne_head κ false, I.tail_ne_head κ true⟩

/-- An arc of the color owned by an ordinary vertex, ending in the allowed set `Al`. -/
def GStep (Al : Option I.Node → Prop) (o o' : Option I.Node) : Prop :=
  (∃ n, o = some n ∧ ¬ I.IsSink n ∧ (o' = I.head n false ∨ o' = I.head n true)) ∧ Al o'

/-- **First exit**: a route from an owner in `J` to a vertex that is not an owner in `J` leaves
the owners through a touched vertex. -/
theorem first_exit (J : Finset I.Node) (Al : Option I.Node → Prop) {o o' : Option I.Node}
    (h : ReflTransGen (GStep Al) o o')
    (ho : o ∈ (J.filter fun κ => ¬ I.IsSink κ).image some)
    (ho' : o' ∉ (J.filter fun κ => ¬ I.IsSink κ).image some) :
    ∃ o'', o'' ∈ I.touched J ∧ o'' ∉ (J.filter fun κ => ¬ I.IsSink κ).image some ∧ Al o'' := by
  revert ho
  induction h using ReflTransGen.head_induction_on with
  | refl => intro ho; exact absurd ho ho'
  | @head o₀ o₁ hstep _ ih =>
    intro ho
    by_cases h1 : o₁ ∈ (J.filter fun κ => ¬ I.IsSink κ).image some
    · exact ih h1
    · obtain ⟨⟨n, rfl, -, hhead⟩, hAl⟩ := hstep
      refine ⟨o₁, ?_, h1, hAl⟩
      simp only [Finset.mem_image, Finset.mem_filter, Option.some.injEq] at ho
      obtain ⟨κ, ⟨hκJ, -⟩, rfl⟩ := ho
      simp only [touched, Finset.mem_biUnion, scope, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨κ, hκJ, by tauto⟩

/-- Arcs of `D` lift to routes `v u, t_e, v w` in the gadget. -/
theorem route_of_reach (Al : Option I.Node → Prop) (hAt : ∀ e, Al (some (.t e)))
    (hAv : ∀ u, u ≠ I.x → u ≠ I.y → Al (some (.v u))) {u w : V} (h : I.Reach u w)
    (hw : Al (some (.v w))) : ReflTransGen (GStep Al) (some (.v u)) (some (.v w)) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hr hadj ih =>
    rename_i u' w'
    obtain ⟨hx, hy, hw'⟩ := hadj
    have hns := not_isSink_v hx hy
    have hs1 : GStep Al (some (.v u')) (some (.t (I.mkArc u' w' ⟨hx, hy, hw'⟩))) := by
      refine ⟨⟨_, rfl, hns, ?_⟩, hAt _⟩
      rcases hw' with h1 | h2
      · left; rw [head_v_false hx hy]; congr 2; exact Subtype.ext (by simp [arc1, mkArc, h1])
      · right; rw [head_v_true hx hy, out2_of_eq_some hx hy h2]; rfl
    have hs2 : GStep Al (some (.t (I.mkArc u' w' ⟨hx, hy, hw'⟩))) (some (.v w')) :=
      ⟨⟨_, rfl, not_isSink_t _, Or.inr (by simp [head, mkArc])⟩, hw⟩
    exact ((ih (hAv u' hx hy)).tail hs1).tail hs2

theorem gstep_c1_p (Al : Option I.Node → Prop) (h : Al (some .p)) :
    GStep Al (some .c1) (some .p) := ⟨⟨.c1, rfl, not_isSink_c1, Or.inr rfl⟩, h⟩
theorem gstep_c2_q (Al : Option I.Node → Prop) (h : Al (some .q)) :
    GStep Al (some .c2) (some .q) := ⟨⟨.c2, rfl, not_isSink_c2, Or.inr rfl⟩, h⟩
theorem gstep_p_a (Al : Option I.Node → Prop) (h : Al (some (.v I.a))) :
    GStep Al (some .p) (some (.v I.a)) := ⟨⟨.p, rfl, not_isSink_p, Or.inr rfl⟩, h⟩
theorem gstep_q_b (Al : Option I.Node → Prop) (h : Al (some (.v I.b))) :
    GStep Al (some .q) (some (.v I.b)) := ⟨⟨.q, rfl, not_isSink_q, Or.inr rfl⟩, h⟩

/-- Every ordinary vertex has a route to a sink avoiding `z` (used for `j = 0`). -/
theorem route_to_sink (hN : I.Normalized) (n : I.Node) (hn : ¬ I.IsSink n) :
    ∃ s, I.IsSink s ∧ ReflTransGen (GStep (· ≠ none)) (some n) (some s) := by
  have hAt : ∀ e : I.Arc, (some (Node.t e) : Option I.Node) ≠ none := fun _ => by simp
  have hAv : ∀ u, u ≠ I.x → u ≠ I.y → (some (Node.v u) : Option I.Node) ≠ none := fun _ _ _ => by simp
  have hv : ∀ u, ∃ s, I.IsSink s ∧ ReflTransGen (GStep (· ≠ none)) (some (.v u)) (some s) := by
    intro u
    rcases hN.2.1 u with h | h
    · exact ⟨_, isSink_vx, route_of_reach _ hAt hAv h (by simp)⟩
    · exact ⟨_, isSink_vy, route_of_reach _ hAt hAv h (by simp)⟩
  cases n with
  | c1 => exact ⟨_, isSink_vy, ReflTransGen.single ⟨⟨.c1, rfl, not_isSink_c1, Or.inl rfl⟩, by simp⟩⟩
  | c2 => exact ⟨_, isSink_vx, ReflTransGen.single ⟨⟨.c2, rfl, not_isSink_c2, Or.inl rfl⟩, by simp⟩⟩
  | p =>
    obtain ⟨s, hs, hr⟩ := hv I.a
    exact ⟨s, hs, ReflTransGen.head (gstep_p_a _ (by simp)) hr⟩
  | q =>
    obtain ⟨s, hs, hr⟩ := hv I.b
    exact ⟨s, hs, ReflTransGen.head (gstep_q_b _ (by simp)) hr⟩
  | v u => exact hv u
  | t e =>
    obtain ⟨s, hs, hr⟩ := hv e.1.2
    exact ⟨s, hs, ReflTransGen.head ⟨⟨.t e, rfl, not_isSink_t e, Or.inr (by simp [head])⟩,
      by simp⟩ hr⟩

/-- Every ordinary vertex is reached from an entrance avoiding `z` and the sinks (case
`j = 2`). -/
theorem route_from_entrance (hN : I.Normalized) (n : I.Node) (hn : ¬ I.IsSink n) :
    ReflTransGen (GStep I.IsOrd) (some .c1) (some n) ∨
      ReflTransGen (GStep I.IsOrd) (some .c2) (some n) := by
  have hAt : ∀ e : I.Arc, I.IsOrd (some (Node.t e)) := fun e => not_isSink_t e
  have hAv : ∀ u, u ≠ I.x → u ≠ I.y → I.IsOrd (some (Node.v u)) :=
    fun u hx hy => not_isSink_v hx hy
  have ha : ReflTransGen (GStep I.IsOrd) (some .c1) (some (.v I.a)) :=
    (ReflTransGen.single (gstep_c1_p _ not_isSink_p)).tail
      (gstep_p_a _ (not_isSink_v I.hax I.hay))
  have hb : ReflTransGen (GStep I.IsOrd) (some .c2) (some (.v I.b)) :=
    (ReflTransGen.single (gstep_c2_q _ not_isSink_q)).tail
      (gstep_q_b _ (not_isSink_v I.hbx I.hby))
  have hv : ∀ u, u ≠ I.x → u ≠ I.y → ReflTransGen (GStep I.IsOrd) (some .c1) (some (.v u)) ∨
      ReflTransGen (GStep I.IsOrd) (some .c2) (some (.v u)) := by
    intro u hx hy
    rcases hN.1 u with h | h
    · exact Or.inl (ha.trans (route_of_reach _ hAt hAv h (hAv u hx hy)))
    · exact Or.inr (hb.trans (route_of_reach _ hAt hAv h (hAv u hx hy)))
  cases n with
  | c1 => exact Or.inl ReflTransGen.refl
  | c2 => exact Or.inr ReflTransGen.refl
  | p => exact Or.inl (ReflTransGen.single (gstep_c1_p _ not_isSink_p))
  | q => exact Or.inr (ReflTransGen.single (gstep_c2_q _ not_isSink_q))
  | v u =>
    have hx : u ≠ I.x := fun h => hn (Or.inl (by rw [h]))
    have hy : u ≠ I.y := fun h => hn (Or.inr (by rw [h]))
    exact hv u hx hy
  | t e =>
    obtain ⟨hx, hy, hw⟩ := e.2
    have hstep : GStep I.IsOrd (some (.v e.1.1)) (some (.t e)) := by
      refine ⟨⟨_, rfl, not_isSink_v hx hy, ?_⟩, not_isSink_t e⟩
      rcases hw with h1 | h2
      · left; rw [head_v_false hx hy]; congr 2; exact Subtype.ext (Prod.ext rfl h1)
      · right; rw [head_v_true hx hy, out2_of_eq_some hx hy h2]; rfl
    rcases hv e.1.1 hx hy with h | h
    · exact Or.inl (h.tail hstep)
    · exact Or.inr (h.tail hstep)

/-- The routes `z, c₁, p, a, …, x` avoiding `y` and `z, c₂, q, b, …, y` avoiding `x` (case
`j = 1`). -/
theorem route_c1_x (hN : I.Normalized) :
    ReflTransGen (GStep (I := I) fun o => o ≠ none ∧ o ≠ some (.v I.y)) (some .c1)
      (some (.v I.x)) := by
  let Al : Option I.Node → Prop := fun o => o ≠ none ∧ o ≠ some (.v I.y)
  have hAt : ∀ e : I.Arc, Al (some (Node.t e)) := fun _ => ⟨by simp, by simp⟩
  have hAv : ∀ u, u ≠ I.x → u ≠ I.y → Al (some (Node.v u)) :=
    fun _ _ hy => ⟨by simp, fun h => hy (Node.v.inj (Option.some.inj h))⟩
  exact ((ReflTransGen.single (gstep_c1_p Al (by simp [Al]))).tail
    (gstep_p_a Al (by simp [Al, I.hay]))).trans (route_of_reach Al hAt hAv hN.2.2.1 (by simp [Al, I.hxy]))

theorem route_c2_y (hN : I.Normalized) :
    ReflTransGen (GStep (I := I) fun o => o ≠ none ∧ o ≠ some (.v I.x)) (some .c2)
      (some (.v I.y)) := by
  let Al : Option I.Node → Prop := fun o => o ≠ none ∧ o ≠ some (.v I.x)
  have hAt : ∀ e : I.Arc, Al (some (Node.t e)) := fun _ => ⟨by simp, by simp⟩
  have hAv : ∀ u, u ≠ I.x → u ≠ I.y → Al (some (Node.v u)) :=
    fun _ hx _ => ⟨by simp, fun h => hx (Node.v.inj (Option.some.inj h))⟩
  exact ((ReflTransGen.single (gstep_c2_q Al (by simp [Al]))).tail
    (gstep_q_b Al (by simp [Al, I.hbx]))).trans
    (route_of_reach Al hAt hAv hN.2.2.2 (by simp [Al, I.hxy.symm]))

end Instance

end Pfaffian
