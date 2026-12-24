module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Dropping a common neighbor with large components off the cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A C : Finset V} {x y a c q e f : V}

private theorem cyclePair (bad : BadP G S x y) (ha : a ∈ S)
    (part : A ∈ parts G (S \ {a})) (hx : x ∈ A) (hy : y ∈ A) :
    Connected G A ∧ PairBound G A := by
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp part
  exact ⟨conn, (below_piece bad.below conn (sub.trans Finset.sdiff_subset) ha
    (by grind) (Finset.one_lt_card.mpr ⟨x,hx,y,hy,bad.ne⟩)).1⟩

private theorem sideCover (bad : BadP G S x y) (ha : a ∈ S)
    (large : C ∈ largeParts G (off S a A)) (edge : Edge G C c q) :
    Covers G C {c} {q} := by
  obtain ⟨part, size⟩ := mem_largeParts.mp large
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp part
  have sub' : C ⊆ S \ {a} := sub.trans Finset.sdiff_subset
  have pair := (below_piece bad.below conn (sub'.trans Finset.sdiff_subset) ha
    (by grind) size).1
  exact near_cover conn pair edge.1 edge.2.1 edge.2.2.ne (.inl edge.2.2)

private theorem outsideInfo (hx : x ∈ A) (hy : y ∈ A) (hc : c ∈ off S a A) :
    c ∈ S ∧ c ≠ a ∧ c ≠ x ∧ c ≠ y := by
  simp [off] at hc
  grind

private theorem groupedPlays
    (bad : BadP G S x y) (ha : a ∈ S) (ax : G.Adj a x) (ay : G.Adj a y)
    (hx : x ∈ A) (hy : y ∈ A) (hc : c ∈ off S a A) (hq : q ∈ off S a A)
    (ac : G.Adj a c) (cq : G.Adj c q) :
    Reach G S {x} {a,x,y,q} ∧ Reach G S {x,y} {a,x,c} := by
  have xc := outsideInfo hx hy hc
  have xq := outsideInfo hx hy hq
  have sx := bad.hx
  have sy := bad.hy
  have xy := bad.ne
  have na := ax.ne
  have nb := ay.ne
  have nc := cq.ne
  have one : Step G S {x} {y,a} :=
    step_single_to_pair ⟨sy,ha,ay.symm⟩ sx xy.symm ax
  have two : Step G S {y,a} {y,q,c} := by
    apply opening_step cq.symm ac.symm
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have three : Step G S {y,q,c} {a,x,y,q} := by
    apply opening_step ax.symm ac
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have other : Step G S {x,y} {a,x,c} := by
    apply opening_step ac.symm ay
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  exact ⟨(one.reach.tail two).tail three, other.reach⟩

private theorem twoPlays
    (bad : BadP G S x y) (ha : a ∈ S) (ax : G.Adj a x) (ay : G.Adj a y)
    (hx : x ∈ A) (hy : y ∈ A) (hc : c ∈ off S a A) (hq : q ∈ off S a A)
    (ac : G.Adj a c) (cq : G.Adj c q)
    (he : e ∈ off S a A) (hf : f ∈ off S a A) (ae : G.Adj a e) (ef : G.Adj e f)
    (ce : c ≠ e) (cf : c ≠ f) (qe : q ≠ e) :
    Reach G S {x} {a,c,f,y} ∧ Reach G S {x,y} {a,e,q,x,y} := by
  have xc := outsideInfo hx hy hc
  have xq := outsideInfo hx hy hq
  have sx := bad.hx
  have sy := bad.hy
  have xy := bad.ne
  have na := ax.ne
  have nb := ay.ne
  have nc := cq.ne
  have xe := outsideInfo hx hy he
  have xf := outsideInfo hx hy hf
  have nd := ef.ne
  have one : Step G S {x} {y,a} :=
    step_single_to_pair ⟨sy,ha,ay.symm⟩ sx xy.symm ax
  have two : Step G S {y,a} {y,f,e} := by
    apply opening_step ef.symm ae.symm
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have three : Step G S {y,f,e} {a,c,f,y} := by
    apply opening_step ac.symm ae
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have four : Step G S {x,y} {x,e,a} := by
    apply opening_step ae.symm ay
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have five : Step G S {x,e,a} {x,e,q,c} := by
    apply opening_step cq.symm ac.symm
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have six : Step G S {x,e,q,c} {a,e,q,x,y} := by
    apply opening_step ay.symm ac
    all_goals first | (ext z; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  exact ⟨(one.reach.tail two).tail three, (four.reach.tail five).tail six⟩

theorem cycle_drop_grouped (bad : BadP G S x y)
    (ha : a ∈ S) (ax : G.Adj a x) (ay : G.Adj a y) (om : Omissible G S a)
    (part : A ∈ parts G (S \ {a})) (hx : x ∈ A) (hy : y ∈ A)
    (pos : 0 < (largeParts G (off S a A)).card)
    (ne : (largeParts G (off S a A)).card ≠ 2) : False := by
  obtain ⟨board, sep, ra, root⟩ := rooted_split bad.conn ha part
  obtain ⟨C, large⟩ := Finset.card_pos.mp pos
  obtain ⟨split, rest, rooted, erase⟩ := large_peel root large
  have count : (largeParts G (off S a A \ C)).card ≠ 1 := by
    rw [erase, Finset.card_erase_of_mem large]
    omega
  obtain ⟨pc, size⟩ := mem_largeParts.mp large
  obtain ⟨c,q,ac,edge⟩ := rooted_pair root pc size
  have sub := (part_split pc).1
  obtain ⟨first,second⟩ := groupedPlays bad ha ax ay hx hy (sub edge.1)
    (sub edge.2.1) ac edge.2.2
  obtain ⟨conn,pair⟩ := cyclePair bad ha part hx hy
  have left := covers_swap (covers_pair conn (pairBound_apply pair hx hy bad.ne))
  have right := covers_swap (sideCover bad ha large edge)
  rw [split, apart_union_right] at sep
  rw [split, ← Finset.union_assoc] at board
  have cover := covers_apart left right sep.1
  have bound : alpha G S ≤ alpha G (A ∪ C) + alpha G (off S a A \ C) := by
    have pieces : S \ {a} = A ∪ off S a A := (part_split part).2.1
    rw [split, ← Finset.union_assoc] at pieces
    rw [← om.alpha_sdiff, pieces, alpha_apart (apart_union_left.mpr ⟨sep.2,rest⟩)]
  have out : a ∉ A ∪ C := by simp [ra.1, show a ∉ C from fun h => root.1 (sub h)]
  refine badP_group bad rooted count (apart_union_left.mpr ⟨sep.2,rest⟩) out
    cover first second board.ge ?_ ?_ ?_ ?_ bound
  · rw [← board, Finset.inter_eq_left.mpr first.wellFormed.2]
    ext; simp
  · rw [← board, Finset.inter_eq_left.mpr second.wellFormed.2]
    ext; simp
  · rw [← board]; simp
  · rw [← board]; simp

private theorem closeTwo {H J : Finset V} (bad : BadP G S x y) (om : Omissible G S a)
    (cover : Covers G (S \ {a}) H J)
    (first : Reach G S {x} (insert a H))
    (second : Reach G S {x,y} (insert a J)) : False := by
  have subs : H ⊆ S \ {a} ∧ J ⊆ S \ {a} := by
    obtain ⟨_, _, ⟨_, p, _⟩, ⟨_, r, _⟩, _⟩ := cover
    exact ⟨p.wellFormed.1, r.wellFormed.1⟩
  exact badP_close bad first second Finset.sdiff_subset (by grind) (by grind)
    (by grind) (by grind) cover om.alpha_sdiff.ge

theorem cycle_drop_two (bad : BadP G S x y)
    (ha : a ∈ S) (ax : G.Adj a x) (ay : G.Adj a y) (om : Omissible G S a)
    (part : A ∈ parts G (S \ {a})) (hx : x ∈ A) (hy : y ∈ A)
    (two : (largeParts G (off S a A)).card = 2) : False := by
  obtain ⟨_, sep, _, root⟩ := rooted_split bad.conn ha part
  obtain ⟨C,E,L,c,q,e,f,lc,le,_,ac,cq,ae,ef,_,split,ce,cl,el,_,ind⟩ :=
    large_two root two
  have sc := (part_split (mem_largeParts.mp lc).1).1
  have se := (part_split (mem_largeParts.mp le).1).1
  have dis := Finset.disjoint_left.mp ce.1
  obtain ⟨first,second⟩ := twoPlays bad ha ax ay hx hy (sc cq.1) (sc cq.2.1)
    ac cq.2.2 (se ef.1) (se ef.2.1) ae ef.2.2
    (fun h => dis cq.1 (h ▸ ef.1)) (fun h => dis cq.1 (h ▸ ef.2.1))
    (fun h => dis cq.2.1 (h ▸ ef.1))
  obtain ⟨conn,pair⟩ := cyclePair bad ha part hx hy
  have main := covers_pair conn (pairBound_apply pair hy hx bad.ne.symm)
  have sides := covers_apart (sideCover bad ha lc cq) (covers_swap (sideCover bad ha le ef)) ce
  have leaves : Covers G L ∅ ∅ := by
    have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
    refine covers_fixed (Finset.empty_subset _) (Finset.empty_subset _)
      (by simpa [pegs] using ind) (by simpa [pegs] using ind) ?_
    simp [pegs]
    omega
  have board : S \ {a} = A ∪ off S a A := (part_split part).2.1
  rw [split] at sep board
  have cover := covers_apart main (covers_apart sides leaves (apart_union_left.mpr ⟨cl,el⟩)) sep
  rw [← board] at cover
  refine closeTwo bad om cover ?_ ?_
  · convert first using 1
    ext; simp; grind
  · convert second using 1
    ext; simp; grind

end FoolsSolitaire
