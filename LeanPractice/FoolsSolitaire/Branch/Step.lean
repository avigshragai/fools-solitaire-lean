module

public import LeanPractice.FoolsSolitaire.Branch.Split
public import LeanPractice.FoolsSolitaire.Branch.One

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem branch_step (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card)
    (ih : Below G S) (lb : LeafBound G S) : BranchBound G S := by
  intro c om x hx xc
  rcases branch_or_leaf S conn size ih om hx xc with done | ⟨t, leaf⟩
  · exact done
  · exact branch_leaf_case conn ih lb leaf om hx xc

end FoolsSolitaire
