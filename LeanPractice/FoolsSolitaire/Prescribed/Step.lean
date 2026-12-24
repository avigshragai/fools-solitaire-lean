module

public import LeanPractice.FoolsSolitaire.Prescribed.Cycle
public import LeanPractice.FoolsSolitaire.Prescribed.Bridges
public import LeanPractice.FoolsSolitaire.Prescribed.Leaf

/-! # Induction step for prescribed openings -/

@[expose] public section

namespace FoolsSolitaire

theorem prescribed_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card) (ih : Below G S) :
    PrescribedBound G S := by
  constructor
  · intro x hx
    by_cases leaf : ∃ t, LeafAt G S x t
    · obtain ⟨t, ht⟩ := leaf
      exact (prescribed_leaf conn ih ht).1
    by_cases cycle : TwoAt G S x
    · exact prescribed_cycle conn ih hx cycle
    exact prescribed_bridges conn size ih hx cycle (fun t ht => leaf ⟨t, ht⟩)
  · intro c t leaf
    exact (prescribed_leaf conn ih leaf).2

end FoolsSolitaire
