module

public import LeanPractice.FoolsSolitaire.Results.Main
public import LeanPractice.FoolsSolitaire.Results.Disconnected
public import LeanPractice.FoolsSolitaire.Results.FourCycle
public import LeanPractice.FoolsSolitaire.Results.Boundary
public import LeanPractice.FoolsSolitaire.Results.Witnesses

/-! # Fool's solitaire bounds and sharpness on the four-cycle -/

@[expose] public section

namespace FoolsSolitaire

theorem fourCycle_sharp : Connected fourCycle fourBoard ∧ alpha fourCycle fourBoard = 2 ∧
    F fourCycle fourBoard = 1 := by
  refine ⟨fourCycle_connected, fourCycle_alpha, ?_⟩
  obtain ⟨i, _, best⟩ := F_attained fourCycle fourCycle_connected.1
  exact best.symm.trans (fourCycle_one i)

end FoolsSolitaire
