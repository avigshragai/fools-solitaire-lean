module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Deleting the marked vertex of a triangle or square -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L H J K M : Finset V} {x y a : V}

private theorem close_extra (bad : BadP G S x y) (om : Omissible G S y)
    (board : S \ {y} = A ∪ (B ∪ L)) (sep : Apart G A (B ∪ L))
    (bl : Apart G B L) (ind : Independent G L L)
    (left : Covers G A H J) (right : Covers G B K M)
    (first : Reach G S {x} (insert y (H ∪ K)))
    (second : Reach G S {x,y} (insert y (J ∪ M))) : False := by
  have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  have fixed : Covers G L ∅ ∅ := covers_fixed (by simp [WellFormed]) (by simp [WellFormed])
    (by simpa [pegs] using ind) (by simpa [pegs] using ind)
    (by simp only [pegs, Finset.sdiff_empty]; omega)
  have both := covers_apart left (covers_apart right fixed bl) sep
  rw [Finset.union_empty, Finset.union_empty, ← board] at both
  have hsub : H ∪ K ⊆ S \ {y} := by
    obtain ⟨_, _, ⟨_, play, _⟩, _⟩ := both
    exact play.wellFormed.1
  have jsub : J ∪ M ⊆ S \ {y} := by
    obtain ⟨_, _, _, ⟨_, play, _⟩, _⟩ := both
    exact play.wellFormed.1
  exact badP_close bad first second Finset.sdiff_subset (by grind) (by grind)
    (by grind) (by grind) both om.alpha_sdiff.ge

theorem cycle_drop_marked (bad : BadP G S x y) (om : Omissible G S y)
    (ha : a ∈ S) (xa : G.Adj x a) (ya : G.Adj y a)
    (cycle : G.Adj x y ∨ ∃ b ∈ S, b ≠ a ∧ G.Adj x b ∧ G.Adj y b) : False := by
  obtain ⟨A, part, hx⟩ := part_exists G
    (show x ∈ S \ {y} by simp [bad.hx, bad.ne])
  obtain ⟨ca, sub, closed⟩ := mem_parts_iff.mp part
  have haA := closed x hx a (by simp [ha, ya.ne.symm]) xa
  obtain ⟨board, sep, ra, root⟩ := rooted_split bad.conn bad.hy part
  have asub : A ⊆ S := sub.trans Finset.sdiff_subset
  have pa := (below_piece bad.below ca asub bad.hy ra.1
    (Finset.one_lt_card.mpr ⟨x, hx, a, haA, xa.ne⟩)).1
  have split : S \ {y} = A ∪ off S y A := (part_split part).2.1
  have idle : Reach G S {x,y} {y,x} := by
    rw [Finset.pair_comm y x]
    exact .refl (Finset.insert_subset bad.hx (Finset.singleton_subset_iff.mpr bad.hy))
  by_cases one : (largeParts G (off S y A)).card = 1
  case neg =>
    have first := (step_single_to_pair (G := G) ⟨bad.hy, ha, ya⟩ bad.hx
      bad.ne.symm xa.symm).reach
    have cover := near_cover ca pa haA hx xa.ne.symm (.inl xa.symm)
    refine badP_group bad root one sep ra.1 cover first idle (by rw [← board])
      (by rw [← board]; exact Finset.inter_eq_left.mpr first.wellFormed.2)
      (by rw [← board]; exact Finset.inter_eq_left.mpr idle.wellFormed.2)
      (by rw [← board]; simp) (by rw [← board]; simp) ?_
    rw [← om.alpha_sdiff, split, alpha_apart sep]
  obtain ⟨B, L, c, q, big, yc, ⟨hc, hq, cq⟩, _, extra, bl, _, ind⟩ := large_one root one
  obtain ⟨bp, size⟩ := mem_largeParts.mp big
  obtain ⟨cb, subB, _⟩ := mem_parts_iff.mp bp
  have bsub : B ⊆ S := subB.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have out : y ∉ B := fun h => root.1 (subB h)
  have pb := (below_piece bad.below cb bsub bad.hy out size).1
  have left := covers_pair ca (pairBound_apply pa haA hx xa.ne.symm)
  have right := covers_pair cb (pairBound_apply pb hq hc cq.ne.symm)
  have away {w : V} (hw : w ∈ A) : w ≠ y ∧ w ≠ c ∧ w ≠ q := by
    have diff {v : V} (hv : v ∈ B) : w ≠ v := by
      rintro rfl
      exact Finset.disjoint_left.mp sep.1 hw (subB hv)
    exact ⟨fun e => ra.1 (e ▸ hw), diff hc, diff hq⟩
  have yq : y ≠ q := fun e => out (e ▸ hq)
  have feed {I : Finset V} {w : V} (hw : w ∈ A) (p : Reach G S I {y,w}) :
      Reach G S I {q,c,w} := by
    obtain ⟨wy, wc, wq⟩ := away hw
    exact p.tail (opening_step cq.symm yc.symm (bsub hq) (bsub hc) p.wellFormed.2
      (by simp [yq.symm, wq.symm]) (by simp [yc.ne.symm, wc.symm]) (by simp)
      (by unfold jump; grind))
  have finish {I : Finset V} {w t : V} (hw : w ∈ A) (ht : t ∈ A) (tw : t ≠ w)
      (ty : G.Adj t y) (p : Reach G S I {q,c,w}) :
      Reach G S I {t,y,q,w} ∧ (G.Adj y w → Reach G S I {t,y,q,c}) := by
    obtain ⟨wy, wc, wq⟩ := away hw
    obtain ⟨_, tc, tq⟩ := away ht
    have free : t ∉ ({q,c,w} : Finset V) := by simp [tc, tq, tw]
    have mid : y ∉ ({q,c,w} : Finset V) := by simp [yq, yc.ne, wy.symm]
    have := cq.ne
    exact ⟨p.tail (opening_step ty yc (asub ht) bad.hy p.wellFormed.2 free mid
      (by simp) (by unfold jump; grind)), fun yw =>
      p.tail (opening_step ty yw (asub ht) bad.hy p.wellFormed.2 free mid
        (by simp) (by unfold jump; grind))⟩
  rw [extra] at split sep
  have second := finish hx haA xa.ne.symm ya.symm (feed hx idle)
  rcases cycle with xy | ⟨b, hb, ba, xb, yb⟩
  · have start : Reach G S {x} {y,a} := by
      rw [Finset.pair_comm y a]
      exact (step_single_to_pair ⟨ha, bad.hy, ya.symm⟩ bad.hx xa.ne.symm xy.symm).reach
    have first := (finish haA hx xa.ne xy (feed haA start)).1
    apply close_extra bad om split sep bl ind (covers_swap left) right
    · convert first using 1; grind
    · convert second.2 xy.symm using 1; grind
  · have hbA := closed x hx b (by simp [hb, yb.ne.symm]) xb
    have start := (step_single_to_pair (G := G) ⟨bad.hy, hb, yb⟩ bad.hx
      bad.ne.symm xb.symm).reach
    have first := (finish hbA haA ba.symm ya.symm (feed hbA start)).2 yb
    apply close_extra bad om split sep bl ind left (covers_swap right)
    · convert first using 1; grind
    · convert second.1 using 1; grind

end FoolsSolitaire
