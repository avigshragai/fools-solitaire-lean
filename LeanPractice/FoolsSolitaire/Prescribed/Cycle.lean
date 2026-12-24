module

public import LeanPractice.FoolsSolitaire.Prescribed.Geometry
public import LeanPractice.FoolsSolitaire.Prescribed.Extra

/-! # Prescribed starts on a cycle through the opening hole -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x : V}

theorem prescribed_cycle (conn : Connected G S) (ih : Below G S) (hx : x ∈ S)
    (cycle : TwoAt G S x) : R G S x := by
  obtain ⟨d, w, om, edge, xw, play, A, ha, xa, wa, t, ta, dt, tw⟩ :=
    cycle_deletion hx cycle
  refine ⟨hx, ?_⟩
  by_cases one : (largeParts G (off S d A)).card = 1
  · exact Nat.le.step (prescribed_one_extra conn ih om ha wa ta tw.symm edge.2.2 dt one play)
  obtain ⟨board, sep, ra, root⟩ := rooted_split conn om.1 ha
  obtain ⟨ca, sub, _⟩ := mem_parts_iff.mp ha
  have size : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨x, xa, w, wa, xw⟩
  have smaller := below_piece ih ca (sub.trans Finset.sdiff_subset) om.1 ra.1 size
  have bound := (smaller.2.1.1 w wa).2
  have earn := earn_opt ca (Finset.singleton_subset_iff.mpr wa)
    (.inl (Finset.singleton_nonempty w))
  have score := rooted_batch_finish ih root one sep ra.1 earn play
    (by rw [← board])
    (by rw [← board]; exact Finset.inter_eq_left.mpr play.wellFormed.2)
    (by rw [← board]; simp)
  have split : S \ {d} = A ∪ off S d A := (part_split ha).2.1
  rw [← om.alpha_sdiff, split, alpha_apart sep]
  omega

end FoolsSolitaire
