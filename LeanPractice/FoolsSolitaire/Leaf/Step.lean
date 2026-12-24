module

public import LeanPractice.FoolsSolitaire.Leaf.Neighbor
public import LeanPractice.FoolsSolitaire.Leaf.Marked
public import LeanPractice.FoolsSolitaire.Leaf.Grouped
public import LeanPractice.FoolsSolitaire.Leaf.Sibling

/-! # Paired scores for a leaf and any distinct second hole -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem leaf_step (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card)
    (ih : Below G S) (pres : PrescribedBound G S) (x s y : V)
    (leaf : LeafAt G S x s) (hy : y ∈ S) (ne : x ≠ y) : P G S x y := by
  by_cases ys : y = s
  · subst y
    exact leaf_neighbor conn ih pres leaf
  by_contra fail
  have bad : BadP G S x y := ⟨conn, ih, leaf.1.1, hy, ne, fail⟩
  have hyH : y ∈ S \ {x, s} := Finset.mem_sdiff.mpr ⟨hy, by simp [ne.symm, ys]⟩
  obtain ⟨A, pa, ya⟩ := part_exists G hyH
  by_cases small : A.card ≤ 1
  · have unique : ∀ v ∈ S, G.Adj y v → v = s := by
      intro v hv yv
      by_contra vs
      have vx : v ≠ x := by
        rintro rfl
        exact ys (leaf.2 y hy yv.symm)
      have vh : v ∈ S \ {x, s} := Finset.mem_sdiff.mpr ⟨hv, by simp [vx, vs]⟩
      have va := (mem_parts_iff.mp pa).2.2 y ya v vh yv
      exact yv.ne (Finset.card_le_one.mp small y ya v va)
    obtain ⟨v, hv, yv⟩ := connected_neighbor conn size hy
    have adj : G.Adj y s := unique v hv yv ▸ yv
    exact leaf_sibling bad leaf ⟨⟨hy, leaf.1.2.1, adj⟩, unique⟩
  have big : A ∈ largeParts G (S \ {x, s}) := mem_largeParts.mpr ⟨pa, by omega⟩
  by_cases one : (largeParts G ((S \ {x, s}) \ A)).card = 1
  · exact leaf_marked bad leaf big ya one
  · exact leaf_grouped bad leaf big ya one

end FoolsSolitaire
