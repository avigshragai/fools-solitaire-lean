module

public import LeanPractice.FoolsSolitaire.Endgame.First
public import LeanPractice.FoolsSolitaire.Endgame.Second

/-! # The marked side is a singleton -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B : Finset V} {x y c : V}

theorem two_sides_small (h : TwoSides G S x y A B c) : A = {y} := by
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h.ctx.mark)
  intro z hz
  apply Finset.mem_singleton.mpr
  by_contra ne
  have size : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨z, hz, y, h.ctx.mark, ne⟩
  apply two_sides_target h size
  by_cases count : (largeParts G (A \ {y})).card = 1
  · exact two_sides_one h size count
  · exact two_sides_grouped h size count

end FoolsSolitaire
