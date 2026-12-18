import Pfaffian.Expansion
import Pfaffian.LinkageTree

/-!
# The expansion property and Corollary 8
-/

open Matrix Finset Relation

set_option linter.unusedSectionVars false

namespace Pfaffian

namespace Instance

variable {V : Type*} [DecidableEq V] [Fintype V] {I : Instance V}

/-- An owner that does not offer `z` points to sinks or to owners that do. -/
theorem head_target (κ : I.Node) (hκ : ¬ I.IsSink κ) (hb : ∀ b, I.head κ b ≠ none) (b : Bool)
    {n : I.Node} (h : I.head κ b = some n) :
    I.IsSink n ∨ I.head n false = none ∨ I.head n true = none := by
  cases κ with
  | c1 =>
    cases b <;> simp [head] at h <;> subst h
    · exact Or.inl isSink_vy
    · exact Or.inr (Or.inl rfl)
  | c2 =>
    cases b <;> simp [head] at h <;> subst h
    · exact Or.inl isSink_vx
    · exact Or.inr (Or.inl rfl)
  | p => exact absurd rfl (hb false)
  | q => exact absurd rfl (hb false)
  | t e => exact absurd rfl (hb false)
  | v u =>
    have hx : u ≠ I.x := fun h => hκ (Or.inl (by rw [h]))
    have hy : u ≠ I.y := fun h => hκ (Or.inr (by rw [h]))
    cases b
    · rw [head_v_false hx hy] at h
      cases h
      exact Or.inr (Or.inl rfl)
    · rw [head_v_true hx hy] at h
      cases h2 : I.h2 u with
      | none =>
        have := hb true
        rw [head_v_true hx hy, out2_of_eq_none hx hy h2] at this
        exact absurd rfl this
      | some w =>
        rw [out2_of_eq_some hx hy h2] at h
        cases h
        exact Or.inr (Or.inl rfl)

theorem mem_touched {J : Finset I.Node} {κ : I.Node} (hκ : κ ∈ J) {o : Option I.Node}
    (ho : o = I.tail κ ∨ o = I.head κ false ∨ o = I.head κ true) : o ∈ I.touched J := by
  simp only [touched, Finset.mem_biUnion, scope, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨κ, hκ, ho⟩

/-- **Expansion property**: in a normalized instance every proper nonempty set
`J` of colors touches at least `|J| + 2` vertices. -/
theorem expansion (hN : I.Normalized) (J : Finset I.Node) (hJ : J.Nonempty)
    (hJu : J ≠ Finset.univ) : J.card + 2 ≤ (I.touched J).card := by
  set S := J.filter fun κ => ¬ I.IsSink κ with hS
  set Sset := S.image some with hSset
  have hSset_card : Sset.card = S.card := card_image_of_injective _ (Option.some_injective _)
  have hmemS : ∀ n, some n ∈ Sset ↔ n ∈ J ∧ ¬ I.IsSink n := by
    intro n; simp [Sset, S]
  have hnone : none ∉ Sset := by simp [Sset]
  have hsinkS : ∀ n, I.IsSink n → some n ∉ Sset := fun n hn h => ((hmemS n).1 h).2 hn
  have hSsub : Sset ⊆ I.touched J := by
    intro o ho
    simp only [Sset, S, Finset.mem_image, Finset.mem_filter] at ho
    obtain ⟨κ, ⟨hκJ, hκs⟩, rfl⟩ := ho
    exact mem_touched hκJ (Or.inl (tail_of_not_sink hκs).symm)
  suffices hX : ∃ X : Finset (Option I.Node), X ⊆ I.touched J ∧ Disjoint X Sset ∧
      (J.filter I.IsSink).card + 2 ≤ X.card by
    obtain ⟨X, hXt, hXd, hXc⟩ := hX
    have h1 : (Sset ∪ X).card = Sset.card + X.card := card_union_of_disjoint hXd.symm
    have h2 : (Sset ∪ X).card ≤ (I.touched J).card := card_le_card (union_subset hSsub hXt)
    have h3 : (J.filter I.IsSink).card + S.card = J.card :=
      card_filter_add_card_filter_not (s := J) I.IsSink
    omega
  have hvx : (Node.v I.x : I.Node) ≠ .v I.y := vx_ne_vy
  by_cases hyJ : (Node.v I.y : I.Node) ∈ J <;> by_cases hxJ : (Node.v I.x : I.Node) ∈ J
  · -- `j = 2`
    have hcard : (J.filter I.IsSink).card ≤ 2 := by
      refine (card_le_card (s := J.filter I.IsSink) (t := {.v I.x, .v I.y}) ?_).trans
        Finset.card_le_two
      intro n hn; simp only [Finset.mem_filter, IsSink] at hn; simp [hn.2]
    obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ ∉ J := by
      by_contra h; push Not at h; exact hJu (Finset.eq_univ_of_forall h)
    have hκ₀s : ¬ I.IsSink κ₀ := by rintro (rfl | rfl) <;> contradiction
    obtain ⟨o, hot, hoS, hoOrd⟩ : ∃ o, o ∈ I.touched J ∧ o ∉ Sset ∧ I.IsOrd o := by
      by_cases hc1 : some .c1 ∈ Sset
      · by_cases hc2 : some .c2 ∈ Sset
        · have ht : some κ₀ ∉ Sset := fun h => hκ₀ ((hmemS κ₀).1 h).1
          rcases route_from_entrance hN κ₀ hκ₀s with h | h
          · exact first_exit J _ h hc1 ht
          · exact first_exit J _ h hc2 ht
        · exact ⟨_, mem_touched hxJ (Or.inr (Or.inr (by simp [head_vx]))), hc2, not_isSink_c2⟩
      · exact ⟨_, mem_touched hyJ (Or.inr (Or.inr (by simp [head_vy]))), hc1, not_isSink_c1⟩
    have ho1 : o ≠ none := by rintro rfl; exact hoOrd
    have ho2 : o ≠ some (.v I.x) := by rintro rfl; exact hoOrd isSink_vx
    have ho3 : o ≠ some (.v I.y) := by rintro rfl; exact hoOrd isSink_vy
    refine ⟨{none, some (.v I.x), some (.v I.y), o}, ?_, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact mem_touched hyJ (Or.inl (by simp [tail]))
      · exact mem_touched hxJ (Or.inr (Or.inl (by simp [head_vx])))
      · exact mem_touched hyJ (Or.inr (Or.inl (by simp [head_vy])))
      · exact hot
    · rw [Finset.disjoint_left]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hnone
      · exact hsinkS _ isSink_vx
      · exact hsinkS _ isSink_vy
      · exact hoS
    · rw [Finset.card_insert_of_notMem (by simp [ho1.symm]),
        Finset.card_eq_three.2 ⟨_, _, _, fun h => hvx (Option.some.inj h), ho2.symm, ho3.symm,
          rfl⟩]
      omega
  · -- `j = 1`, color 1
    have hcard : (J.filter I.IsSink).card ≤ 1 := by
      refine (card_le_card (s := J.filter I.IsSink) (t := {.v I.y}) ?_).trans
        (Finset.card_singleton _).le
      intro n hn
      simp only [Finset.mem_filter, IsSink] at hn
      rcases hn with ⟨hnJ, rfl | rfl⟩
      · exact absurd hnJ hxJ
      · simp
    obtain ⟨o, hot, hoS, ho1, ho2⟩ : ∃ o, o ∈ I.touched J ∧ o ∉ Sset ∧ o ≠ none ∧
        o ≠ some (.v I.y) := by
      by_cases hc1 : some .c1 ∈ Sset
      · obtain ⟨o, h1, h2, h3, h4⟩ := first_exit J _ (route_c1_x hN) hc1 (hsinkS _ isSink_vx)
        exact ⟨o, h1, h2, h3, h4⟩
      · exact ⟨_, mem_touched hyJ (Or.inr (Or.inr (by simp [head_vy]))), hc1, by simp, by simp⟩
    refine ⟨{none, some (.v I.y), o}, ?_, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact mem_touched hyJ (Or.inl (by simp [tail]))
      · exact mem_touched hyJ (Or.inr (Or.inl (by simp [head_vy])))
      · exact hot
    · rw [Finset.disjoint_left]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hnone
      · exact hsinkS _ isSink_vy
      · exact hoS
    · rw [Finset.card_eq_three.2 ⟨_, _, _, by simp, ho1.symm, ho2.symm, rfl⟩]
      omega
  · -- `j = 1`, color 2
    have hcard : (J.filter I.IsSink).card ≤ 1 := by
      refine (card_le_card (s := J.filter I.IsSink) (t := {.v I.x}) ?_).trans
        (Finset.card_singleton _).le
      intro n hn
      simp only [Finset.mem_filter, IsSink] at hn
      rcases hn with ⟨hnJ, rfl | rfl⟩
      · simp
      · exact absurd hnJ hyJ
    obtain ⟨o, hot, hoS, ho1, ho2⟩ : ∃ o, o ∈ I.touched J ∧ o ∉ Sset ∧ o ≠ none ∧
        o ≠ some (.v I.x) := by
      by_cases hc2 : some .c2 ∈ Sset
      · obtain ⟨o, h1, h2, h3, h4⟩ := first_exit J _ (route_c2_y hN) hc2 (hsinkS _ isSink_vy)
        exact ⟨o, h1, h2, h3, h4⟩
      · exact ⟨_, mem_touched hxJ (Or.inr (Or.inr (by simp [head_vx]))), hc2, by simp, by simp⟩
    refine ⟨{none, some (.v I.x), o}, ?_, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact mem_touched hxJ (Or.inl (by simp [tail]))
      · exact mem_touched hxJ (Or.inr (Or.inl (by simp [head_vx])))
      · exact hot
    · rw [Finset.disjoint_left]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hnone
      · exact hsinkS _ isSink_vx
      · exact hoS
    · rw [Finset.card_eq_three.2 ⟨_, _, _, by simp, ho1.symm, ho2.symm, rfl⟩]
      omega
  · -- `j = 0`
    have hcard : (J.filter I.IsSink).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro n hn (rfl | rfl) <;> contradiction
    have hJord : ∀ κ ∈ J, ¬ I.IsSink κ := by
      rintro κ hκ (rfl | rfl) <;> contradiction
    by_cases hz : ∃ κ ∈ J, I.head κ false = none ∨ I.head κ true = none
    · obtain ⟨κ, hκJ, hκz⟩ := hz
      obtain ⟨s, hs, hr⟩ := route_to_sink hN κ (hJord κ hκJ)
      obtain ⟨o, hot, hoS, ho⟩ := first_exit J _ hr ((hmemS κ).2 ⟨hκJ, hJord κ hκJ⟩)
        (hsinkS s hs)
      refine ⟨{none, o}, ?_, ?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rcases hκz with h | h
          · exact mem_touched hκJ (Or.inr (Or.inl h.symm))
          · exact mem_touched hκJ (Or.inr (Or.inr h.symm))
        · exact hot
      · rw [Finset.disjoint_left]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hnone
        · exact hoS
      · rw [Finset.card_pair (Ne.symm ho)]; omega
    · push Not at hz
      obtain ⟨κ, hκJ⟩ := hJ
      have hb : ∀ b, I.head κ b ≠ none := by
        intro b; cases b
        · exact (hz κ hκJ).1
        · exact (hz κ hκJ).2
      have hout : ∀ b, I.head κ b ∉ Sset := by
        intro b hmem
        cases hh : I.head κ b with
        | none => exact hb b hh
        | some n =>
          rw [hh, hmemS] at hmem
          rcases head_target κ (hJord κ hκJ) hb b hh with h | h | h
          · exact hmem.2 h
          · exact (hz n hmem.1).1 h
          · exact (hz n hmem.1).2 h
      refine ⟨{I.head κ false, I.head κ true}, ?_, ?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_touched hκJ (Or.inr (Or.inl rfl))
        · exact mem_touched hκJ (Or.inr (Or.inr rfl))
      · rw [Finset.disjoint_left]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hout false
        · exact hout true
      · rw [Finset.card_pair (head_false_ne_true κ)]; omega

/-- **Corollary 8**, mathematical content.  For the ternary rows of the
construction (one per color: tail and two distinct heads) and the all-positive assignment,
whose opposite pairs are exactly the two arcs of each color:
* the baseline is a spanning tree with determinant `+1`;
* a choice of one arc per color giving a spanning tree with determinant `-1` exists iff the
  instance has a directed two-linkage;
* for normalized instances the expansion condition holds. -/
theorem corollary6 {K : Type*} [Field K] [CharZero K] :
    (∀ κ : I.Node, (I.scope κ).card = 3) ∧
    (I.M K I.baseline).det = 1 ∧
    ((∃ χ, (I.M K χ).det = -1) ↔ I.HasLinkage) ∧
    (I.Normalized → ∀ J : Finset I.Node, J.Nonempty → J ≠ Finset.univ →
      J.card + 2 ≤ (I.touched J).card) :=
  ⟨card_scope, det_baseline, ⟨fun ⟨χ, h⟩ => linkage_of_negative χ h, negative_of_linkage⟩,
    fun hN J hJ hJu => expansion hN J hJ hJu⟩

end Instance

end Pfaffian
