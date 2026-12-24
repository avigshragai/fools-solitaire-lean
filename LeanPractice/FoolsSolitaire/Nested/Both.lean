module

public import LeanPractice.FoolsSolitaire.Nested.BothEdge
public import LeanPractice.FoolsSolitaire.Nested.BothSmall
public import LeanPractice.FoolsSolitaire.Nested.BothTwo
public import LeanPractice.FoolsSolitaire.Nested.BothGrouped

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {s t y : V}

theorem nested_both (h : BadQ G S s t y) (left : Good G S s t y)
    (right : Good G S t s y) : False := by
  obtain ⟨A, B, l⟩ := badQ_wing h left
  obtain ⟨E, C, r⟩ := badQ_wing (badQ_swap h) right
  by_cases st : G.Adj s t
  · exact both_edge h l r st
  let Y := A ∩ E
  let k := (largeParts G (Y \ {y})).card
  by_cases zero : k = 0
  · exact both_isolated h l r st zero
  by_cases two : k = 2
  · exact both_two h l r st two
  exact both_grouped h l r st (Nat.pos_of_ne_zero zero) two

end FoolsSolitaire
