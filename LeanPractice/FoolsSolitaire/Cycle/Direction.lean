module

public import LeanPractice.FoolsSolitaire.Cycle.Spare

/-! # The deferred direction in §5.3 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y a b d w : V}

private theorem direction_one (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
    (ya : y ≠ a) (yb : y ≠ b) (yA : y ∈ A) :
    (largeParts G (off S d A)).card = 1 := by
  by_contra count
  obtain ⟨board, sep, ra, rd⟩ := rooted_split bad.conn arm.hd arm.part
  obtain ⟨first, second⟩ := pick_open arm bad.hy bad.ne.symm ya yb
  have wy : w ≠ y := by rcases arm.choice with h | h <;> grind
  have ca := (mem_parts_iff.mp arm.part).1
  have ia := below_piece bad.below ca (by grind) arm.hd ra.1
    (Finset.one_lt_card.mpr ⟨w, arm.wA, y, yA, wy⟩)
  have cover := covers_pair ca (pairBound_apply ia.1 arm.wA yA wy)
  refine badP_group bad rd count sep ra.1 cover first second (by grind) ?_ ?_
    (by grind) (by grind) ?_
  · rw [← board, Finset.inter_eq_left.mpr first.wellFormed.2]
  · rw [← board, Finset.inter_eq_left.mpr second.wellFormed.2]
  · have del : S \ {d} = A ∪ off S d A := by
      have := ra.1
      have := rd.1
      grind
    rw [← arm.omissible.alpha_sdiff, del, alpha_apart sep]

theorem direction_near (bad : BadP G S x y) (arm : PickArm G S x a b b a A)
    (ya : y ≠ a) (yA : y ∈ A) (byAdj : G.Adj b y) (nbx : ¬ G.Adj b x)
    (one : (largeParts G (off S b A)).card = 1) : ¬ Near G S x y := by
  intro near
  have localNear : Near G A x y := by
    rcases near with xy | ⟨r, hr, xr, ry⟩
    · exact .inl xy
    · have rb : r ≠ b := by rintro rfl; exact nbx xr.symm
      exact .inr ⟨r, arm.neighbor hr rb (.inl xr), xr, ry⟩
  obtain ⟨board, sep, ra, rd⟩ := rooted_split bad.conn arm.hb arm.part
  obtain ⟨B, L, c, q, big, bc, cq, _, split, bl, _, ind⟩ := large_one rd one
  rw [split] at board sep rd
  have ba := ra.1
  have out := rd.1
  have del : S \ {b} = A ∪ (B ∪ L) := by grind
  have ca := (mem_parts_iff.mp arm.part).1
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  have cb := (mem_parts_iff.mp part).1
  have ia := below_piece bad.below ca (by grind) arm.hb ba
    (Finset.one_lt_card.mpr ⟨x, arm.xA, y, yA, bad.ne⟩)
  have ib := below_piece bad.below cb (by grind) arm.hb
    (fun h => out (Finset.mem_union_left _ h)) size
  have left := covers_swap (near_cover ca ia.1 arm.xA yA bad.ne localNear)
  have right := covers_swap (covers_pair cb (pairBound_apply ib.1 cq.1 cq.2.1 cq.2.2.ne))
  have fixed : Covers G L ∅ ∅ := by
    apply covers_fixed (Finset.empty_subset _) (Finset.empty_subset _)
    · simpa [pegs] using ind
    · simpa [pegs] using ind
    · have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
      simp [pegs]
      omega
  have cover := covers_apart left (covers_apart right fixed bl) sep
  rw [Finset.union_empty, Finset.union_empty] at cover
  have dis := Finset.disjoint_left.mp sep.1
  have xa := arm.xA
  have aa := arm.wA
  have hx := bad.hx
  have hy := bad.hy
  have ne := bad.ne
  have bx := arm.bx
  have first := (pick_open arm hy ne.symm ya byAdj.symm.ne).1
  obtain ⟨hc, hq, adj⟩ := cq
  have mid : Step G S {b,a} {q,c,a} := by
    refine opening_step adj.symm bc.symm ?_ ?_ first.wellFormed.2 ?_ ?_ (by simp) ?_
    all_goals grind [jump]
  have play := first.tail mid
  have last : Step G S {q,c,a} {y,b,q,c} := by
    refine opening_step byAdj.symm arm.ab.symm hy arm.hb play.wellFormed.2 ?_ ?_ (by simp) ?_
    all_goals grind [jump]
  have second : Step G S {x,y} {c,b,x} := by
    refine opening_step bc.symm byAdj ?_ arm.hb ?_ ?_ ?_ (by simp) ?_
    all_goals grind [jump]
  refine badP_close bad (play.tail last) second.reach (by grind) ?_ ?_ ?_ ?_ cover ?_
  · grind
  · grind
  · grind
  · grind
  · rw [← arm.omissible.alpha_sdiff, del]

theorem direction_deferred (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
    (ya : y ≠ a) (yb : y ≠ b) (yA : y ∈ A) :
    Deferred G S x y a b A ∧ d = b ∧ w = a := by
  have one := direction_one bad arm ya yb yA
  have contacts : ∀ t ∈ A, G.Adj d t → t = w ∨ t = y := by
    intro t ht dt
    exact or_iff_not_imp_left.mpr fun tw => by
      by_contra ty
      exact direction_spare bad arm ya yb yA one ht dt tw ty
  rcases arm.choice with ⟨rfl, rfl⟩ | ⟨db, wa, comp⟩
  · exact False.elim ((contacts x arm.xA arm.xa.symm).elim arm.bx.symm bad.ne)
  · subst d w
    obtain ⟨t, ht, bt, ta⟩ := arm.contact
    have byAdj : G.Adj b y := (contacts t ht bt |>.resolve_left ta) ▸ bt
    have nbx : ¬ G.Adj b x := fun bx =>
      (contacts x arm.xA bx).elim arm.xa.ne bad.ne
    exact ⟨⟨bad.hx, arm.ha, arm.hb, bad.hy, arm.bx, bad.ne.symm, ya, arm.xa, arm.ab,
      byAdj, comp, arm.part, arm.xA, arm.wA, yA, one, contacts,
      direction_near bad arm ya yA byAdj nbx one⟩, rfl, rfl⟩

end FoolsSolitaire
