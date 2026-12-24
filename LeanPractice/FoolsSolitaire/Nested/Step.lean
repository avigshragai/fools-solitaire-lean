module

public import LeanPractice.FoolsSolitaire.Nested.Both
public import LeanPractice.FoolsSolitaire.Nested.One

@[expose] public section

namespace FoolsSolitaire

theorem nested_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card) (ih : Below G S) :
    NestedBound G S := by
  clear size
  intro s hs t ht y hy hst hsy hty
  by_contra fail
  have bad : BadQ G S s t y := ⟨conn, ih, hs, ht, hy, hst, hsy, hty, fail⟩
  by_cases left : Good G S s t y
  · by_cases right : Good G S t s y
    · exact nested_both bad left right
    · exact nested_one bad left right
  have right := (good_either conn hs ht hy hst hsy hty).resolve_left left
  exact nested_one (badQ_swap bad) right left

end FoolsSolitaire
