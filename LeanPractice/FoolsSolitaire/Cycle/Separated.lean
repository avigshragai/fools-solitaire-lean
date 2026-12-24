module

public import LeanPractice.FoolsSolitaire.Cycle.DetachedSmall
public import LeanPractice.FoolsSolitaire.Cycle.DetachedNear
public import LeanPractice.FoolsSolitaire.Cycle.DetachedFar

/-! # Separated marked vertex, §5.5 rows 1–9 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y a b d w : V}

theorem cycle_separated (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
    (ya : y ≠ a) (yb : y ≠ b) (out : y ∉ A)
    (contact : ∃ t ∈ A, G.Adj d t ∧ t ≠ w ∧ Near G A w t) : False := by
  obtain ⟨t, ht, dt, tw, near⟩ := contact
  have yd : y ≠ d := by rcases arm.choice with h | h <;> grind
  obtain ⟨Y, part, hy⟩ := part_exists G
    (show y ∈ S \ {d} from Finset.mem_sdiff.mpr ⟨bad.hy, by simp [yd]⟩)
  by_cases size : 2 ≤ Y.card
  · by_cases dy : G.Adj d y
    · exact detached_marked bad arm out part hy ht dt tw dy size
    have root : RootedAt G d (S \ {d}) := by
      refine ⟨by simp, ?_⟩
      have restore : insert d (S \ {d}) = S := by
        have := arm.hd
        ext
        grind
      rw [restore]
      exact bad.conn
    obtain ⟨u, v, du, edge⟩ := rooted_pair root part size
    have uy : u ≠ y := fun e => dy (e ▸ du)
    by_cases vy : v = y
    · exact detached_neighbor bad arm out part hy ht dt tw du edge uy near vy
    by_cases one : (largeParts G (off S d A \ Y)).card = 1
    · exact detached_far_extra bad arm out part hy ht dt tw du edge uy near vy one
    · exact detached_far_group bad arm out part hy ht dt tw du edge uy vy one
  · have pos := Finset.card_pos.mpr ⟨y, hy⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show Y.card = 1 by omega)
    have yz := Finset.mem_singleton.mp (hz ▸ hy : y ∈ ({z} : Finset V))
    exact detached_singleton bad arm out part hy ht dt tw (by rw [yz, hz])

end FoolsSolitaire
