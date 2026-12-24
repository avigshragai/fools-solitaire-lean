module

public import LeanPractice.FoolsSolitaire.Endgame.MarkedUnique

/-! # The low contact beyond the marked leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B D : Finset V} {x y c u : V}

private theorem low_contact_count (ih : Below G S) (sub : D ⊆ S)
    (conn : Connected G D) (hu : u ∈ D) (om : Omissible G D u)
    (low : 2 * f G D {u} < alpha G D) :
    (largeParts G (D \ {u})).card = 1 := by
  by_contra count
  have restore : insert u (D \ {u}) = D := by grind
  have root : RootedAt G u (D \ {u}) := ⟨by simp, by rwa [restore]⟩
  obtain ⟨_, K, play, hole, ind, score⟩ :=
    rooted_batch ih (sub hu) (Finset.sdiff_subset.trans sub) root count
  rw [restore] at play
  -- The batch ends with u vacant, so restoring u adds no occupied vertex.
  have same : pegs (D \ {u}) K = pegs D K := by unfold pegs; grind
  rw [same] at ind score
  rw [om.alpha_sdiff] at score
  exact (Nat.not_le_of_lt low) (earn_after_full (.refl play.wellFormed.1)
    ⟨K, play, ⟨Finset.sdiff_subset, ind.2⟩, score⟩)

theorem marked_core (h : TwoSides G S x y {y} B c) :
    ∃ u ∈ B \ {c}, G.Adj c u ∧
      (∀ v ∈ B \ {c}, G.Adj c v → v = u) ∧
      Connected G (B \ {c}) ∧ 2 ≤ (B \ {c}).card ∧
      alpha G B = 1 + alpha G (B \ {c}) ∧ Omissible G (B \ {c}) u ∧
      2 * f G (B \ {c}) {u} < alpha G (B \ {c}) ∧
      (∀ v, ¬ LeafAt G (B \ {c}) u v) ∧
      (largeParts G ((B \ {c}) \ {u})).card = 1 ∧ Apart G {x} (B \ {c}) := by
  obtain ⟨u, hu, cu, unique⟩ := marked_unique h
  obtain ⟨conn, size⟩ := marked_connected h
  obtain ⟨_, total, contactOm⟩ := marked_forced h
  have om := contactOm u hu cu
  have low := (marked_contact_low h hu cu).2
  obtain ⟨board, _, _, _, _, _, leaf, _⟩ := marked_base h
  have sub : B \ {c} ⊆ S := by grind
  refine ⟨u, hu, cu, unique, conn, size, total, om, low, ?_,
    low_contact_count h.ctx.bad.below sub conn hu om low, ?_⟩
  · intro v edge
    have cb := h.cb
    have small := below_piece h.ctx.bad.below conn sub (z := c) (by grind) (by simp) size
    have bound := small.2.2.2.1 u v edge
    rw [om.alpha_sdiff] at bound
    exact (Nat.not_le_of_lt low) bound
  · have out := (two_sides_layout h).2.2.2.2.2.1.1
    refine ⟨by simp [out], ?_⟩
    intro a ha v hv adj
    obtain rfl := Finset.mem_singleton.mp ha
    have := leaf.2 v (by grind) adj
    grind

end FoolsSolitaire
