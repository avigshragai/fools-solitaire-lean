module

public import LeanPractice.FoolsSolitaire.Prescribed.LeafLow

/-! # The leaf inequality from the prescribed bound -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem leaf_bound_step (S : Finset V) (conn : Connected G S) (_size : 2 ≤ S.card)
    (ih : Below G S) (pre : PrescribedBound G S) : LeafBound G S := by
  intro c t leaf
  by_cases om : Omissible G S c
  · have score := le_of_not_gt (leaf_low_impossible S conn ih pre leaf om)
    exact (alpha_mono G Finset.sdiff_subset).trans score
  · have forced := (compulsory_iff leaf.1.1).mpr om
    have deletion := alpha_delete_compulsory forced
    have score := (pre.1 c leaf.1.1).2
    omega

end FoolsSolitaire
