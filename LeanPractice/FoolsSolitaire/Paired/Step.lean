module

public import LeanPractice.FoolsSolitaire.Endgame.Exit
public import LeanPractice.FoolsSolitaire.Cycle.Step
public import LeanPractice.FoolsSolitaire.Leaf.Step

/-! # The ordered pair bound by cases on the first hole -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem pair_step (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card)
    (ih : Below G S) (pre : PrescribedBound G S) : PairBound G S := by
  intro x hx y hy ne
  by_cases cyc : TwoAt G S x
  · exact cycle_step S conn size ih x hx y hy ne cyc
  by_cases leaf : ∃ s, LeafAt G S x s
  · obtain ⟨s, hs⟩ := leaf
    exact leaf_step S conn size ih pre x s y hs hy ne
  exact bridge_step S conn size ih pre x hx y hy ne cyc (fun s hs => leaf ⟨s, hs⟩)

end FoolsSolitaire
