module

public import LeanPractice.FoolsSolitaire.Openings.RootGroups

/-! # Orientations and component counts for the nested bound -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V]

structure BadQ (G : SimpleGraph V) (S : Finset V) (s t y : V) : Prop where
  conn : Connected G S
  below : Below G S
  hs : s ∈ S
  ht : t ∈ S
  hy : y ∈ S
  hst : s ≠ t
  hsy : s ≠ y
  hty : t ≠ y
  fail : ¬ Q G S s t y

def Good (G : SimpleGraph V) (S : Finset V) (s t y : V) : Prop :=
  ∃ A ∈ parts G (S \ {s}), t ∈ A ∧ y ∈ A

structure Wing (G : SimpleGraph V) (S : Finset V) (s t y : V) (A B : Finset V) : Prop where
  part : A ∈ parts G (S \ {s})
  ht : t ∈ A
  hy : y ∈ A
  large : largeParts G (off S s A) = {B}
  avoid : ∀ I, MaximumIndependent G S I → s ∉ I
  contact : ∀ z ∈ A, G.Adj s z → z = t ∨ z = y

variable {G : SimpleGraph V} {S A : Finset V} {s t y : V}

theorem badQ_swap (h : BadQ G S s t y) : BadQ G S t s y := by
  refine ⟨h.conn, h.below, h.ht, h.hs, h.hy, h.hst.symm, h.hty, h.hsy, ?_⟩
  rintro ⟨_, _, _, _, _, _, score⟩
  apply h.fail
  refine ⟨h.hs, h.ht, h.hy, h.hst, h.hsy, h.hty, ?_⟩
  rwa [Finset.pair_comm s t, Finset.insert_comm s t]

private theorem good_of_contact {u : V} (conn : Connected G A) (sub : A ⊆ S \ {s})
    (hy : y ∈ A) (hu : u ∈ A) (ht : t ∈ S \ {s}) (adj : G.Adj u t) :
    Good G S s t y := by
  obtain ⟨B, hb, tb⟩ := part_exists G ht
  have closed := (mem_parts_iff.mp hb).2
  have ub := closed.2 t tb u (sub hu) adj.symm
  exact ⟨B, hb, tb, connected_subset_closed conn sub closed ⟨u, hu, ub⟩ hy⟩

theorem good_either (conn : Connected G S) (hs : s ∈ S) (ht : t ∈ S) (hy : y ∈ S)
    (hst : s ≠ t) (hsy : s ≠ y) (hty : t ≠ y) :
    Good G S s t y ∨ Good G S t s y := by
  have left : y ∈ S \ {s, t} := by simp [hy, hsy.symm, hty.symm]
  obtain ⟨A, ha, ya⟩ := part_exists G left
  obtain ⟨ca, sub, _⟩ := mem_parts_iff.mp ha
  have deleted : ({s, t} : Finset V) ⊆ S :=
    Finset.insert_subset hs (Finset.singleton_subset_iff.mpr ht)
  obtain ⟨u, hu, v, hv, adj⟩ := part_contact conn deleted
    (Finset.insert_nonempty _ _) ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Or.inr (good_of_contact ca (by grind) ya hu (by grind) adj)
  · exact Or.inl (good_of_contact ca (by grind) ya hu (by grind) adj)

theorem badQ_group (h : BadQ G S s t y) (ha : A ∈ parts G (S \ {s}))
    (ta : t ∈ A) (ya : y ∈ A) : (largeParts G (off S s A)).card = 1 := by
  by_contra count
  obtain ⟨board, sep, rootA, rootD⟩ := rooted_split h.conn h.hs ha
  obtain ⟨sub, split, _⟩ := part_split ha
  have ca := (mem_parts_iff.mp ha).1
  have inside : A ⊆ S := sub.trans Finset.sdiff_subset
  have pair := (below_piece h.below ca inside h.hs rootA.1
    (Finset.one_lt_card.mpr ⟨t, ta, y, ya, h.hty⟩)).1 t ta y ya h.hty
  have finish (J : Finset V) (valid : J ⊆ A) (ne : J.Nonempty) :
      2 * f G A J + alpha G (off S s A) ≤ 2 * f G S (insert s J) := by
    have start : insert s J ⊆ S := Finset.insert_subset h.hs (valid.trans inside)
    exact rooted_batch_finish h.below rootD count sep rootA.1
      (earn_opt ca valid (.inl ne)) (.refl start) (by rw [← board])
      (by rw [← board, Finset.inter_eq_left.mpr start]) (by rw [← board]; simp)
  have first := finish {t} (by simp [ta]) (Finset.singleton_nonempty _)
  have second := finish {t, y} (Finset.insert_subset ta (Finset.singleton_subset_iff.mpr ya))
    (Finset.insert_nonempty _ _)
  have bound := alpha_delete_one G S s
  have eq : S \ {s} = A ∪ off S s A := split
  rw [eq, alpha_apart sep] at bound
  have score := pair.2.2.2
  exact h.fail ⟨h.hs, h.ht, h.hy, h.hst, h.hsy, h.hty, by omega⟩

theorem badQ_cut (h : BadQ G S s t y) : ¬ Connected G (S \ {s}) := by
  intro conn
  have ha : S \ {s} ∈ parts G (S \ {s}) :=
    mem_parts_iff.mpr ⟨conn, Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩
  have count := badQ_group h ha (by simp [h.ht, h.hst.symm]) (by simp [h.hy, h.hsy.symm])
  obtain ⟨B, hb⟩ := Finset.card_eq_one.mp count
  have mem := mem_largeParts.mp (show B ∈ largeParts G (off S s (S \ {s})) by simp [hb])
  have size := mem.2.trans (Finset.card_le_card (mem_parts_iff.mp mem.1).2.1)
  simp [off] at size

end FoolsSolitaire
