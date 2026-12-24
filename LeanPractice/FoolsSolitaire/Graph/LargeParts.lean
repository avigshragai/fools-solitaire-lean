module

public import LeanPractice.FoolsSolitaire.Graph.Rooted

/-! # Nonsingleton parts of a rooted board -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} {G : SimpleGraph V} {D A : Finset V}

noncomputable def largeParts (G : SimpleGraph V) (D : Finset V) : Finset (Finset V) :=
  (parts G D).filter (fun A => 2 ≤ A.card)

@[simp]
theorem mem_largeParts : A ∈ largeParts G D ↔ A ∈ parts G D ∧ 2 ≤ A.card :=
  Finset.mem_filter

private theorem parts_connected (h : Connected G A) : parts G A = {A} := by
  ext B
  rw [Finset.mem_singleton, mem_parts_iff]
  constructor
  · rintro ⟨⟨⟨x, hx⟩, _⟩, cl⟩
    exact Finset.Subset.antisymm cl.1
      (connected_subset_closed h (Finset.Subset.refl _) cl ⟨x, cl.1 hx, hx⟩)
  · rintro rfl
    exact ⟨h, Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩

variable [DecidableEq V] {p : V}

theorem large_peel (root : RootedAt G p D) (ha : A ∈ largeParts G D) :
    D = A ∪ (D \ A) ∧ Apart G A (D \ A) ∧ RootedAt G p (D \ A) ∧
      largeParts G (D \ A) = (largeParts G D).erase A := by
  have part := (mem_largeParts.mp ha).1
  have conn := (mem_parts_iff.mp part).1
  obtain ⟨_, eq, sep⟩ := part_split part
  refine ⟨eq, sep, (rooted_peel root sep eq).2, ?_⟩
  have split : parts G D = {A} ∪ parts G (D \ A) :=
    (congrArg (parts G) eq).trans (by rw [parts_apart sep, parts_connected conn])
  ext B
  rw [Finset.mem_erase, mem_largeParts, mem_largeParts, split,
    Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, size⟩
    refine ⟨?_, .inr hb, size⟩
    rintro rfl
    obtain ⟨x, hx⟩ := conn.1
    exact Finset.disjoint_left.mp sep.1 hx ((mem_parts_iff.mp hb).2.1 hx)
  · exact fun ⟨ne, hb, size⟩ => ⟨hb.resolve_left ne, size⟩

theorem large_zero (k : (largeParts G D).card = 0) :
    Independent G D D ∧ alpha G D = D.card ∧
      ∀ p, RootedAt G p D → ∀ x ∈ D, G.Adj p x := by
  have unique {B : Finset V} (hb : B ∈ parts G D) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
      x = y := by
    by_contra ne
    have big := mem_largeParts.mpr ⟨hb, Finset.one_lt_card.mpr ⟨x, hx, y, hy, ne⟩⟩
    rw [Finset.card_eq_zero.mp k] at big
    exact Finset.notMem_empty _ big
  have ind : Independent G D D := by
    refine ⟨Finset.Subset.refl _, ?_⟩
    intro x hx y hy e
    obtain ⟨B, hb, xb⟩ := part_exists G hx
    exact e.ne (unique hb xb ((mem_parts_iff.mp hb).2.2 x xb y hy e))
  refine ⟨ind, le_antisymm (alpha_le fun _ hi => Finset.card_le_card hi.1) ind.card_le_alpha, ?_⟩
  intro p root x hx
  obtain ⟨B, hb, xb⟩ := part_exists G hx
  obtain ⟨u, hu, e⟩ := (rooted_iff.mp root).2 B hb
  exact unique hb hu xb ▸ e

theorem large_one (root : RootedAt G p D) (k : (largeParts G D).card = 1) :
    ∃ A L u v, A ∈ largeParts G D ∧ G.Adj p u ∧ Edge G A u v ∧
      L = D \ A ∧ D = A ∪ L ∧ Apart G A L ∧ RootedAt G p L ∧ Independent G L L := by
  obtain ⟨A, ha⟩ := Finset.card_pos.mp (show 0 < (largeParts G D).card by omega)
  obtain ⟨eq, sep, rest, erase⟩ := large_peel root ha
  obtain ⟨part, size⟩ := mem_largeParts.mp ha
  obtain ⟨u, v, adj, edge⟩ := rooted_pair root part size
  have zero : (largeParts G (D \ A)).card = 0 := by
    rw [erase, Finset.card_erase_of_mem ha, k]
  exact ⟨A, _, u, v, ha, adj, edge, rfl, eq, sep, rest, (large_zero zero).1⟩

theorem large_two (root : RootedAt G p D) (k : (largeParts G D).card = 2) :
    ∃ A B L u v x y, A ∈ largeParts G D ∧ B ∈ largeParts G D ∧ A ≠ B ∧
      G.Adj p u ∧ Edge G A u v ∧ G.Adj p x ∧ Edge G B x y ∧
      L = D \ (A ∪ B) ∧ D = A ∪ B ∪ L ∧ Apart G A B ∧ Apart G A L ∧ Apart G B L ∧
      RootedAt G p L ∧ Independent G L L := by
  obtain ⟨A, ha⟩ := Finset.card_pos.mp (show 0 < (largeParts G D).card by omega)
  obtain ⟨eq, sep, rest, erase⟩ := large_peel root ha
  obtain ⟨part, size⟩ := mem_largeParts.mp ha
  obtain ⟨u, v, adj, edge⟩ := rooted_pair root part size
  have one : (largeParts G (D \ A)).card = 1 := by
    rw [erase, Finset.card_erase_of_mem ha, k]
  obtain ⟨B, L, x, y, hb, adj', edge', diff, split, bl, rl, ind⟩ := large_one rest one
  rw [erase, Finset.mem_erase] at hb
  rw [split, apart_union_right] at sep
  refine ⟨A, B, L, u, v, x, y, ha, hb.2, hb.1.symm, adj, edge, adj', edge',
    ?_, ?_, sep.1, sep.2, bl, rl, ind⟩
  · rw [diff]
    ext z
    simp [and_assoc]
  · exact eq.trans (by rw [split, Finset.union_assoc])

end FoolsSolitaire
