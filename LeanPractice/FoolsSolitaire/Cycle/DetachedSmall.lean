module

public import LeanPractice.FoolsSolitaire.Cycle.Detached

/-! # Detached openings when the marked vertex touches the separator -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A Y D : Finset V} {x y a b d w t : V}

private theorem extra_edge (ih : Below G S) (hd : d ∈ S) (root : RootedAt G d D)
    (sub : D ⊆ S) (one : (largeParts G D).card = 1) :
    ∃ B L c q, D = B ∪ L ∧ Apart G B L ∧ Independent G L L ∧
      c ∈ D ∧ q ∈ D ∧ G.Adj d c ∧ G.Adj c q ∧
      Covers G B {q} {q,c} ∧ Covers G B {c} {q} := by
  obtain ⟨B, L, c, q, big, dc, ⟨hc, hq, cq⟩, _, eq, sep, _, ind⟩ := large_one root one
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  obtain ⟨conn, bs, _⟩ := mem_parts_iff.mp part
  have pair := (below_piece ih conn (bs.trans sub) hd (fun h => root.1 (bs h)) size).1
  exact ⟨B, L, c, q, eq, sep, ind, bs hc, bs hq, dc, cq,
    covers_pair conn (pairBound_apply pair hq hc cq.symm.ne),
    near_cover conn pair hc hq cq.ne (.inl cq)⟩

variable (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
  (out : y ∉ A) (part : Y ∈ parts G (S \ {d})) (hy : y ∈ Y)

include bad arm out part hy

private theorem start_detached :
    (Reach G S {x} {d,w} ∧ Reach G S {x,y} {d,w,y}) ∧ PairBound G A := by
  have yd : y ≠ d := by
    have := (part_split part).1 hy
    grind
  have yw : y ≠ w := fun e => out (e.symm ▸ arm.wA)
  have sub := (part_split arm.part).1
  refine ⟨pick_open arm bad.hy bad.ne.symm ?_ ?_,
    (below_piece bad.below (mem_parts_iff.mp arm.part).1 (sub.trans Finset.sdiff_subset)
      bad.hy out (Finset.one_lt_card.mpr ⟨w, arm.wA, x, arm.xA, arm.wx⟩)).1⟩
  all_goals rcases arm.choice with h | h <;> grind

theorem detached_singleton (ht : t ∈ A) (dt : G.Adj d t) (tw : t ≠ w)
    (single : Y = {y}) : False := by
  subst Y
  obtain ⟨_, _, _, _, ry, rd, ca, _, _⟩ := detached_layout bad arm out part hy
  obtain ⟨⟨first, second⟩, pair⟩ := start_detached bad arm out part hy
  obtain ⟨C, pc, _⟩ := part_exists G hy
  obtain ⟨u, hu, du⟩ := (rooted_iff.mp ry).2 C pc
  have dy : G.Adj d y := (Finset.mem_singleton.mp ((part_split pc).1 hu)) ▸ du
  have yw : y ≠ w := fun e => out (e.symm ▸ arm.wA)
  have bound : alpha G {y} ≤ 1 := by
    simpa using (show alpha G {y} ≤ ({y} : Finset V).card from
      alpha_le fun _ hi => Finset.card_le_card hi.1)
  have ind : Independent G {y} (pegs {y} ∅) := by simp [Independent, pegs]
  by_cases one : (largeParts G (off S d A \ {y})).card = 1
  · -- Row 2. Only game II keeps the peg at y.
    obtain ⟨B, L, c, q, eq, sep, fixed, hc, hq, dc, cq, cb, _⟩ :=
      extra_edge bad.below arm.hd rd (by unfold off; grind) one
    simp only [off, Finset.mem_sdiff, Finset.mem_singleton] at hc hq
    have dw := arm.dw.ne
    have de := dy.ne
    have hw := arm.wA
    have ts := (Finset.mem_sdiff.mp ((part_split arm.part).1 ht)).1
    have cy : Covers G {y} {y} ∅ := covers_fixed (by simp [WellFormed])
      (by simp [WellFormed]) (by simp [pegs, Independent]) ind (by simpa [pegs])
    have i : Reach G S {x} {q,c,w} :=
      first.tail (opening_step cq.symm dc.symm hq.1.1.1 hc.1.1.1 first.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    have ii : Reach G S {x,y} {q,c,w,y} :=
      second.tail (opening_step cq.symm dc.symm hq.1.1.1 hc.1.1.1 second.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    have qc := cq.symm.ne
    refine detached_extra bad arm out part hy eq sep fixed
      (covers_pair ca (pairBound_apply pair hw ht tw.symm)) cy cb ?_ ?_
    · exact i.tail (opening_step dy.symm dc bad.hy arm.hd i.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    · exact ii.tail (opening_step dt.symm dy ts arm.hd ii.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  -- Row 1. Game II starts directly with wdy.
  have cy : Covers G {y} ∅ ∅ := covers_fixed (by simp [WellFormed])
    (by simp [WellFormed]) ind ind (by simp [pegs]; omega)
  have wx := arm.wx
  have dx := arm.dx
  have ne := bad.ne
  have yd := dy.symm.ne
  refine detached_group bad arm out part hy one
    (covers_pair ca (pairBound_apply pair arm.wA arm.xA wx)) cy (by simpa using first) ?_
  exact (opening_step arm.dw.symm dy arm.hw arm.hd
    (Finset.insert_subset bad.hx (Finset.singleton_subset_iff.mpr bad.hy))
    (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)).reach

theorem detached_marked (ht : t ∈ A) (dt : G.Adj d t) (tw : t ≠ w)
    (dy : G.Adj d y) (size : 2 ≤ Y.card) : False := by
  obtain ⟨_, ay, _, _, ry, rd, ca, cy, _⟩ := detached_layout bad arm out part hy
  obtain ⟨⟨first, second⟩, pair⟩ := start_detached bad arm out part hy
  obtain ⟨v, hv, yv⟩ := connected_neighbor cy size hy
  have sub := (part_split part).1.trans (show S \ {d} ⊆ S from Finset.sdiff_subset)
  have py := (below_piece bad.below cy sub arm.hd ry.1 size).1
  have cover := near_cover cy py hv hy yv.symm.ne (.inl yv.symm)
  have va : v ∉ A := fun h => Finset.disjoint_left.mp ay.1 h hv
  have vd : v ≠ d := fun e => ry.1 (e ▸ hv)
  have hw := arm.wA
  have de := dy.ne
  have dw := arm.dw.ne
  have ve := yv.ne
  have ts := (Finset.mem_sdiff.mp ((part_split arm.part).1 ht)).1
  have i : Reach G S {x} {v,y,w} :=
    first.tail (opening_step yv.symm dy.symm (sub hv) bad.hy first.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  by_cases one : (largeParts G (off S d A \ Y)).card = 1
  · -- Row 4. The extra component starts at c in I and q in II.
    obtain ⟨B, L, c, q, eq, sep, fixed, hc, hq, dc, cq, _, cb⟩ :=
      extra_edge bad.below arm.hd rd (by unfold off; grind) one
    simp only [off, Finset.mem_sdiff, Finset.mem_singleton] at hc hq
    have qc := cq.symm.ne
    have ii : Reach G S {x,y} {q,c,w,y} :=
      second.tail (opening_step cq.symm dc.symm hq.1.1.1 hc.1.1.1 second.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    refine detached_extra bad arm out part hy eq sep fixed
      (covers_pair ca (pairBound_apply pair hw ht tw.symm)) cover cb ?_ ?_
    · exact i.tail (opening_step dc.symm dy hc.1.1.1 arm.hd i.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    · exact ii.tail (opening_step dt.symm dc ts arm.hd ii.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  -- Row 3. Only game I uses the second contact t.
  refine detached_group bad arm out part hy one
    (covers_swap (covers_pair ca (pairBound_apply pair hw ht tw.symm))) cover ?_
    (by simpa using second)
  exact i.tail (opening_step dt.symm dy ts arm.hd i.wellFormed.2
    (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))

end FoolsSolitaire
