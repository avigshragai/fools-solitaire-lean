module

public import LeanPractice.FoolsSolitaire.Bridges.Bonus

/-! # Adjacent openings with an extra singleton part -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L : Finset V} {x y c t r : V}

private theorem leaf_contact (ctx : BridgeCase G S x y A)
    (split : off S x A = B ∪ L) (sep : Apart G B L)
    (ind : Independent G L L) (hr : r ∈ L) :
    G.Adj x r ∧ Omissible G S x := by
  obtain ⟨board, apart, root, _⟩ := bridge_layout ctx
  obtain ⟨C, pc, rc⟩ := part_exists G hr
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp pc
  have small : ¬ 2 ≤ C.card := by
    intro size
    obtain ⟨v, hv, rv⟩ := connected_neighbor conn size rc
    exact ind.2 r hr v (sub hv) rv
  have part : C ∈ parts G (S \ {x}) := by
    rw [board, parts_apart apart, split, parts_apart sep]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ pc)
  obtain ⟨u, hu, xu⟩ := (rooted_iff.mp root).2 C part
  have eq : u = r := by
    by_contra ne
    exact small (Finset.one_lt_card.mpr ⟨u, hu, r, rc, ne⟩)
  refine ⟨eq ▸ xu, ?_⟩
  by_contra forced
  exact small (compulsory_part_card_ge_two ctx.bad.conn
    ((compulsory_iff ctx.bad.hx).mpr forced) part)

private theorem leaf_fixed {H : Finset V} (ind : Independent G L L) (valid : H ⊆ L) :
    Earn G L H (2 * (L.card - H.card)) := by
  have e := earn_fixed (G := G) (D := L) (H := H) valid
    ⟨Finset.sdiff_subset, (ind.sdiff H).2⟩
  rwa [pegs, Finset.card_sdiff_of_subset valid] at e

private theorem leaf_pair (ctx : BridgeCase G S x y A)
    (big : B ∈ largeParts G (off S x A)) : Connected G B ∧ PairBound G B := by
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  have conn := (mem_parts_iff.mp part).1
  have sub := (bridge_unmarked ctx part).2.2.1
  exact ⟨conn, (ctx.bad.below B sub.1 conn size (Finset.card_lt_card sub)).1⟩

-- Play p q x, then r x q, leaving the initial holes E untouched.
private theorem leaf_open {p q : V} {E : Finset V}
    (hx : x ∈ S) (hp : p ∈ S \ {x}) (hq : q ∈ S \ {x}) (hr : r ∈ S \ {x})
    (pq : G.Adj p q) (xq : G.Adj x q) (xr : G.Adj x r)
    (rp : r ≠ p) (rq : r ≠ q) (sub : E ⊆ S \ {x})
    (pe : p ∉ E) (qe : q ∉ E) (re : r ∉ E) :
    Reach G S (insert x E) (insert x (insert p (insert r E))) := by
  have first : Step G S (insert x E) (insert p (insert q E)) :=
    opening_step pq xq.symm (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1
      (by grind) (by grind) (by grind) (by simp) (by unfold jump; grind)
  exact first.reach.tail (opening_step xr.symm xq (Finset.mem_sdiff.mp hr).1 hx
    first.reach.wellFormed.2 (by grind) (by grind) (by simp) (by unfold jump; grind))

theorem extra_leaf_large (ctx : BridgeCase G S x y A) (xy : G.Adj x y)
    (split : off S x A = B ∪ L) (big : B ∈ largeParts G (off S x A))
    (xc : G.Adj x c) (edge : Edge G B c t) (sep : Apart G B L)
    (ind : Independent G L L) (extra : L.Nonempty) (size : 2 ≤ A.card) : False := by
  obtain ⟨r, hr⟩ := extra
  obtain ⟨xr, om⟩ := leaf_contact ctx split sep ind hr
  obtain ⟨board, apart, _, ra, _⟩ := bridge_layout ctx
  rw [split] at board apart
  obtain ⟨ca, sa, _⟩ := mem_parts_iff.mp ctx.part
  obtain ⟨w, hw, yw⟩ := connected_neighbor ca size ctx.mark
  have pa := (below_piece ctx.bad.below ca (sa.trans Finset.sdiff_subset)
    ctx.bad.hx ra.1 size).1
  obtain ⟨cb, pb⟩ := leaf_pair ctx big
  obtain ⟨hc, ht, ct⟩ := edge
  have coverA := near_cover ca pa hw ctx.mark yw.symm.ne (.inl yw.symm)
  have coverB := near_cover cb pb hc ht ct.ne (.inl ct)
  have coverL : Covers G L ∅ {r} := by
    refine ⟨_, _, leaf_fixed ind (Finset.empty_subset _),
      leaf_fixed ind (Finset.singleton_subset_iff.mpr hr), ?_⟩
    have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
    rw [Finset.card_empty, Finset.card_singleton]
    omega
  have total := covers_apart coverA (covers_apart coverB coverL sep) apart
  rw [← board] at total
  have hy := ctx.mark
  have dis := Finset.disjoint_left.mp apart.1
  have bl := Finset.disjoint_left.mp sep.1
  have sb : B ⊆ S \ {x} := by rw [board]; grind
  have rs : r ∈ S \ {x} := by rw [board]; grind
  have i : Reach G S {x} {x,w,c} := by
    simpa using leaf_open (E := ∅) ctx.bad.hx (sa hw) (sa hy) (sb hc) yw.symm xy xc
      (by grind) (by grind) (by simp) (by simp) (by simp) (by simp)
  have ii := leaf_open (E := {y}) ctx.bad.hx (sb ht) (sb hc) rs ct.symm xc xr
    (by grind) (by grind) (Finset.singleton_subset_iff.mpr (sa hy))
    (by grind) (by grind) (by grind)
  have ws := sa hw
  have cs := sb hc
  have ts := sb ht
  have ys := sa hy
  exact badP_close ctx.bad i ii Finset.sdiff_subset (by grind) (by grind)
    (by grind) (by grind) total om.alpha_sdiff.ge

theorem extra_leaf_singleton (ctx : BridgeCase G S x y {y}) (xy : G.Adj x y)
    (split : off S x {y} = B ∪ L) (big : B ∈ largeParts G (off S x {y}))
    (xc : G.Adj x c) (edge : Edge G B c t) (sep : Apart G B L)
    (ind : Independent G L L) (extra : L.Nonempty) : False := by
  obtain ⟨r, hr⟩ := extra
  obtain ⟨xr, om⟩ := leaf_contact ctx split sep ind hr
  obtain ⟨board, apart, _⟩ := bridge_layout ctx
  rw [split] at board apart
  obtain ⟨yb, yl⟩ := apart_union_right.mp apart
  have cut := apart_union_right.mpr ⟨apart_symm yb, sep⟩
  have fixed := Independent.union (show Independent G {y} {y} by simp [Independent]) ind yl.2
  have valid : ({r} : Finset V) ⊆ {y} ∪ L := by grind
  have coverL : Covers G ({y} ∪ L) {r} {r} := by
    have e := leaf_fixed fixed valid
    refine ⟨_, _, e, e, ?_⟩
    have bound : alpha G ({y} ∪ L) ≤ ({y} ∪ L).card :=
      alpha_le fun _ hi => Finset.card_le_card hi.1
    have pos := Finset.card_pos.mpr (show L.Nonempty from ⟨r, hr⟩)
    rw [Finset.card_union_of_disjoint yl.1, Finset.card_singleton] at bound ⊢
    rw [Finset.card_singleton]
    omega
  obtain ⟨cb, pb⟩ := leaf_pair ctx big
  obtain ⟨hc, ht, ct⟩ := edge
  have total := covers_apart (covers_pair cb (pairBound_apply pb ht hc ct.symm.ne)) coverL cut
  rw [← Finset.union_assoc, Finset.union_comm B, Finset.union_assoc, ← board] at total
  have dis := Finset.disjoint_left.mp apart.1
  have bl := Finset.disjoint_left.mp sep.1
  have cs : c ∈ S \ {x} := by rw [board]; grind
  have ts : t ∈ S \ {x} := by rw [board]; grind
  have rs : r ∈ S \ {x} := by rw [board]; grind
  have i : Reach G S {x} {x,t,r} := by
    simpa using leaf_open (E := ∅) ctx.bad.hx ts cs rs ct.symm xc xr
      (by grind) (by grind) (by simp) (by simp) (by simp) (by simp)
  have first : Step G S {x,y} {t,c,y} :=
    opening_step ct.symm xc.symm (Finset.mem_sdiff.mp ts).1 (Finset.mem_sdiff.mp cs).1
      (Finset.insert_subset ctx.bad.hx (Finset.singleton_subset_iff.mpr ctx.bad.hy))
      (by grind) (by grind) (by simp) (by unfold jump; grind)
  have ii : Reach G S {x,y} {x,t,c,r} :=
    first.reach.tail (opening_step xr.symm xy (Finset.mem_sdiff.mp rs).1 ctx.bad.hx
      first.reach.wellFormed.2 (by grind) (by grind) (by simp) (by unfold jump; grind))
  exact badP_close ctx.bad i ii Finset.sdiff_subset (by grind) (by grind)
    (by grind) (by grind) total om.alpha_sdiff.ge

end FoolsSolitaire
