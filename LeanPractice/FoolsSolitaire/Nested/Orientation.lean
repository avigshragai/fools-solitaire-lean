module

public import LeanPractice.FoolsSolitaire.Nested.Contact
public import LeanPractice.FoolsSolitaire.Nested.ContactRows

/-! # Contact restrictions and the opposite side of a good orientation -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L : Finset V} {p q y u v : V}

private theorem contact_restriction (h : BadQ G S p q y) (ha : A ∈ parts G (S \ {p}))
    (qa : q ∈ A) (ya : y ∈ A) (split : off S p A = B ∪ L)
    (cb : Connected G B) (ind : Independent G L L) (sep : Apart G B L)
    (pu : G.Adj p u) (uv : Edge G B u v)
    (total : alpha G S = alpha G A + alpha G B + L.card) :
    ∀ z ∈ A, G.Adj p z → z = q ∨ z = y := by
  intro z za pz
  by_contra! outside
  obtain ⟨zq, zy⟩ := outside
  obtain ⟨ca, sub, _⟩ := mem_parts_iff.mp ha
  have size : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨q, qa, y, ya, h.hty⟩
  have small := below_piece h.below ca (sub.trans Finset.sdiff_subset) h.hs
    (fun hp => by simpa using sub hp) size
  have bs : B ⊆ S \ {p} := by
    have inside : B ⊆ off S p A := by rw [split]; exact Finset.subset_union_left
    exact inside.trans Finset.sdiff_subset
  have pair := (below_piece h.below cb (bs.trans Finset.sdiff_subset) h.hs
    (fun hp => by simpa using bs hp)
    (Finset.one_lt_card.mpr ⟨u, uv.1, v, uv.2.1, uv.2.2.ne⟩)).1
  obtain ⟨sumUV, _, sumVW⟩ := letters_edge cb pair uv
  have nested := small.2.2.1
  apply h.fail
  refine ⟨h.hs, h.ht, h.hy, h.hst, h.hsy, h.hty, ?_⟩
  have highV (high : alpha G B ≤ 2 * f G B {v}) :
      alpha G S ≤ f G S {p,q} + f G S {p,q,y} + 1 := by
    have row := nested_contact_v h ha qa ya split cb ind sep pu uv za zq zy pz
    obtain ⟨_, _, _, _, _, _, bound⟩ := nested q qa z za y ya zq.symm h.hty zy
    omega
  obtain ⟨w, wa, zw⟩ := connected_neighbor ca size za
  by_cases wq : w = q
  · subst w
    by_cases high : alpha G B ≤ 2 * f G B {v}
    · exact highV high
    have row := nested_contact_w h ha qa ya split cb ind sep pu uv za zq zy pz zw
    have bound := (small.1 z za y ya zy).2.2.2
    omega
  by_cases wy : w = y
  · subst w
    have row := nested_contact_y h ha qa ya split cb ind sep pu uv za zq zy pz zw
    obtain ⟨_, _, _, _, _, _, bound⟩ := nested q qa y ya z za h.hty zq.symm zy.symm
    omega
  by_cases high : alpha G B ≤ 2 * f G B {u}
  · have row := nested_contact_u h ha qa ya split cb ind sep pu uv za zq zy pz wa wq wy zw
    obtain ⟨_, _, _, _, _, _, bound⟩ := nested q qa w wa y ya (Ne.symm wq) h.hty wy
    omega
  exact highV (by omega)

theorem badQ_wing (h : BadQ G S p q y) (good : Good G S p q y) :
    ∃ A B, Wing G S p q y A B := by
  obtain ⟨A, ha, qa, ya⟩ := good
  have count := badQ_group h ha qa ya
  obtain ⟨_, apart, _, root⟩ := rooted_split h.conn h.hs ha
  obtain ⟨B, L, u, v, hb, pu, uv, _, split, sep, _, ind⟩ := large_one root count
  obtain ⟨part, size⟩ := mem_largeParts.mp hb
  have eq : S \ {p} = A ∪ off S p A := (part_split ha).2.1
  have big : B ∈ largeParts G (S \ {p}) := by
    apply mem_largeParts.mpr
    rw [eq, parts_apart apart]
    exact ⟨Finset.mem_union_right _ part, size⟩
  have dis := Finset.disjoint_left.mp apart.1
  have avoid := badQ_omitted h big (by grind) (by grind)
  obtain ⟨I, hi⟩ := alpha_attained G S
  have om : Omissible G S p := ⟨h.hs, I, hi, avoid I hi⟩
  have leaves : alpha G L = L.card :=
    le_antisymm (alpha_le fun _ hj => Finset.card_le_card hj.1) ind.card_le_alpha
  have total : alpha G S = alpha G A + alpha G B + L.card := by
    rw [← om.alpha_sdiff, eq, alpha_apart apart, split, alpha_apart sep, leaves, Nat.add_assoc]
  refine ⟨A, B, ha, qa, ya, ?_, avoid, contact_restriction h ha qa ya split
    (mem_parts_iff.mp part).1 ind sep pu uv total⟩
  obtain ⟨C, hc⟩ := Finset.card_eq_one.mp count
  rw [hc] at hb
  exact (Finset.mem_singleton.mp hb).symm ▸ hc

theorem wing_side (h : BadQ G S p q y) (wing : Wing G S p q y A B) :
    Connected G (S \ A) ∧ S = A ∪ (S \ A) ∧ Disjoint A (S \ A) ∧
    (∀ I, MaximumIndependent G S I → p ∉ I) ∧
    ∃ L u v, S \ A = insert p (B ∪ L) ∧ Independent G L L ∧ Apart G B L ∧
      p ∉ B ∪ L ∧ Connected G B ∧ G.Adj p u ∧ Edge G B u v ∧ Apart G A (B ∪ L) := by
  obtain ⟨board, apart, ra, rd⟩ := rooted_split h.conn h.hs wing.part
  obtain ⟨C, L, u, v, hc, pu, uv, _, split, sep, _, ind⟩ :=
    large_one rd (by rw [wing.large, Finset.card_singleton])
  have cb := (mem_parts_iff.mp (mem_largeParts.mp hc).1).1
  rw [wing.large] at hc
  obtain rfl := Finset.mem_singleton.mp hc
  have side : S \ A = insert p (off S p A) := by
    have out := ra.1
    have hp := h.hs
    unfold off
    grind
  have sub := (part_split wing.part).1.trans Finset.sdiff_subset
  refine ⟨side.symm ▸ rd.2, (Finset.union_sdiff_of_subset sub).symm,
    Finset.disjoint_sdiff, wing.avoid, L, u, v, ?_, ind, sep, ?_, cb, pu, uv, ?_⟩
  all_goals rw [← split]
  · exact side
  · exact rd.1
  · exact apart

theorem wings_avoid {C D : Finset V} (left : Wing G S p q y A B)
    (right : Wing G S q p y C D) :
    (∀ I, MaximumIndependent G S I → p ∉ I ∧ q ∉ I) ∧
      alpha G (S \ {p,q}) = alpha G S := by
  refine ⟨fun I hi => ⟨left.avoid I hi, right.avoid I hi⟩,
    le_antisymm (alpha_mono G Finset.sdiff_subset) ?_⟩
  obtain ⟨I, hi⟩ := alpha_attained G S
  have dis : Disjoint I ({p,q} : Finset V) := by
    simp [left.avoid I hi, right.avoid I hi]
  have bound := (hi.1.sdiff {p,q}).card_le_alpha
  rwa [Finset.sdiff_eq_self_of_disjoint dis, hi.2] at bound

end FoolsSolitaire
