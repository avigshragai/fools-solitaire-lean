module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Dropping a common neighbor with only singleton parts outside the cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A D H J : Finset V} {x y a : V}

private theorem close_drop (bad : BadP G S x y) (om : Omissible G S a)
    (board : S \ {a} = D) (cover : Covers G D H J)
    (first : Reach G S {x} (insert a H))
    (second : Reach G S {x,y} (insert a J)) : False := by
  subst D
  have subs : H ⊆ S \ {a} ∧ J ⊆ S \ {a} := by
    obtain ⟨_, _, ⟨_, p, _⟩, ⟨_, q, _⟩, _⟩ := cover
    exact ⟨p.wellFormed.1, q.wellFormed.1⟩
  exact badP_close bad first second Finset.sdiff_subset (by grind) (by grind)
    (by grind) (by grind) cover om.alpha_sdiff.ge

theorem cycle_drop_small (bad : BadP G S x y)
    (ha : a ∈ S) (ax : G.Adj a x) (ay : G.Adj a y) (om : Omissible G S a)
    (part : A ∈ parts G (S \ {a})) (hx : x ∈ A) (hy : y ∈ A)
    (spare : ∃ r ∈ S, G.Adj a r ∧ r ≠ x ∧ r ≠ y)
    (cycle : G.Adj x y ∨ ∃ b ∈ A, G.Adj x b ∧ G.Adj y b)
    (small : (largeParts G (off S a A)).card = 0) : False := by
  obtain ⟨ca, sub, _⟩ := mem_parts_iff.mp part
  obtain ⟨_, sep, ra, root⟩ := rooted_split bad.conn ha part
  have asub : A ⊆ S := sub.trans Finset.sdiff_subset
  have pair := (below_piece bad.below ca asub ha ra.1
    (Finset.one_lt_card.mpr ⟨x, hx, y, hy, bad.ne⟩)).1
  have board : S \ {a} = A ∪ off S a A := (part_split part).2.1
  have valid : ({x,y} : Finset V) ⊆ S :=
    Finset.insert_subset bad.hx (Finset.singleton_subset_iff.mpr bad.hy)
  have ne := bad.ne
  rcases (off S a A).eq_empty_or_nonempty with empty | ⟨s, hs⟩
  · rw [empty, Finset.union_empty] at board
    obtain ⟨r, hr, ar, rx, ry⟩ := spare
    have hrA : r ∈ A := by rw [← board]; simp [hr, ar.ne.symm]
    have first := (step_single_to_pair (G := G) ⟨hr, ha, ar.symm⟩ bad.hx rx ax).reach
    rw [Finset.pair_comm r a] at first
    refine close_drop bad om board (covers_pair ca (pairBound_apply pair hrA hy ry))
      first (Step.reach ?_)
    exact opening_step ar.symm ax hr ha valid (by simp [rx, ry])
      (by simp [ax.ne, ay.ne]) (by simp) (by ext; simp [jump]; grind)
  obtain ⟨ind, count, touch⟩ := large_zero small
  have sa := (touch a root s hs).symm
  have ss := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).1
  have out := (Finset.mem_sdiff.mp hs).2
  have sx : s ≠ x := by grind
  have sy : s ≠ y := by grind
  have second : Reach G S {x,y} {a,x,s} :=
    (opening_step sa ay ss ha valid (by simp [sx, sy]) (by simp [ax.ne, ay.ne])
      (by simp) (by ext; simp [jump]; grind)).reach
  -- Only the second opening spends s. Every other singleton stays in both games.
  have fixed : Covers G (off S a A) ∅ {s} := by
    refine covers_fixed (by simp [WellFormed]) (Finset.singleton_subset_iff.mpr hs)
      (by simpa [pegs] using ind) ?_ ?_
    · exact ⟨Finset.sdiff_subset, fun u hu v hv =>
        ind.2 u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1⟩
    · rw [count]; simp [pegs]
  have finish {I : Finset V} (c : Covers G A I {x})
      (play : Reach G S {x} (insert a I)) : False := by
    have both := covers_apart c fixed sep
    rw [Finset.union_empty, Finset.singleton_union] at both
    exact close_drop bad om board both play second
  rcases cycle with xy | ⟨b, hb, xb, yb⟩
  · apply finish (near_cover ca pair hy hx bad.ne.symm (.inl xy.symm))
    rw [Finset.pair_comm a y]
    exact (step_single_to_pair (G := G) ⟨bad.hy, ha, ay.symm⟩ bad.hx bad.ne.symm ax).reach
  · have first := (step_single_to_pair (G := G) ⟨bad.hy, asub hb, yb⟩
      bad.hx bad.ne.symm xb.symm).reach
    have ab : a ≠ b := fun e => ra.1 (e.symm ▸ hb)
    apply finish (covers_swap (covers_pair ca (pairBound_apply pair hx hy bad.ne)))
    exact first.tail (opening_step ax xb ha bad.hx first.wellFormed.2
      (by simp [ay.ne, ab]) (by simp [bad.ne, xb.ne]) (by simp)
      (by ext; simp [jump]; grind))

end FoolsSolitaire
