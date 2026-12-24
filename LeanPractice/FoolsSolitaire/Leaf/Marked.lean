module

public import LeanPractice.FoolsSolitaire.Leaf.MarkedBasic
public import LeanPractice.FoolsSolitaire.Leaf.MarkedRepair

/-! # A large marked component and one other large branch at a leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y s : V}

theorem leaf_marked (bad : BadP G S x y) (leaf : LeafAt G S x s)
    (big : A ∈ largeParts G (S \ {x, s})) (hy : y ∈ A)
    (one : (largeParts G ((S \ {x, s}) \ A)).card = 1) : False := by
  obtain ⟨root, _, _, al⟩ := leaf_layout bad.conn leaf
  obtain ⟨pa, size⟩ := mem_largeParts.mp big
  obtain ⟨splitA, sepA, rest, _⟩ := large_peel root big
  obtain ⟨B, L, c, d, pb, sc, cd, _, split, bl, _, ind⟩ := large_one rest one
  obtain ⟨z, v, sz, zv⟩ := rooted_pair root pa size
  obtain ⟨ca, sa, _⟩ := mem_parts_iff.mp pa
  obtain ⟨partB, sizeB⟩ := mem_largeParts.mp pb
  obtain ⟨cb, sb, _⟩ := mem_parts_iff.mp partB
  have ihA := below_piece bad.below ca (sa.trans Finset.sdiff_subset) bad.hx
    (fun h => (Finset.mem_sdiff.mp (sa h)).2 (by simp)) size
  have ihB := below_piece bad.below cb
    (sb.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)) bad.hx
    (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (sb h)).1).2 (by simp)) sizeB
  have lim : alpha G L ≤ L.card := alpha_le fun _ h => Finset.card_le_card h.1
  apply bad.fail
  refine ⟨bad.hx, bad.hy, bad.ne, ?_⟩
  rw [al, splitA, alpha_apart sepA, split, alpha_apart bl]
  obtain ⟨first, second, basic⟩ := marked_options bad leaf pa hy pb split bl ind sz zv sc cd
  obtain ⟨uvB, uwB, _⟩ := letters_edge cb ihB.1 cd
  by_cases enough : alpha G A ≤ f G A {z} + f G A {y}
  · omega
  have rz := (ihA.2.1.1 z zv.1).2
  have ry := (ihA.2.1.1 y hy).2
  have lowZ : 2 * f G A {z} < alpha G A := by omega
  have lowY : 2 * f G A {y} < alpha G A := by omega
  have highV := low_surplus (letters_edge ca ihA.1 zv).1 lowZ
  by_cases lowC : 2 * f G B {c} < alpha G B
  · by_cases eq : z = y
    · subst z
      rcases marked_path_or_fixed ca size hy with ⟨u, hu, w, hw, _, yw, _, yu, uw⟩ | fixed
      · -- Rechoose option 2 along the path used in the repaired play.
        have edge : Edge G A y u := ⟨hy, hu, yu⟩
        have option := (marked_options bad leaf pa hy pb split bl ind sz edge sc cd).2.1
        have repair := marked_repaired bad leaf pa hy sz pb sc cd split bl ind hu hw yu uw yw
        have highU := low_surplus (letters_edge ca ihA.1 edge).1 lowY
        have highYW := low_surplus (pairBound_apply ihA.1 hy hw yw).2.2.2 lowY
        omega
      · exact False.elim (Nat.not_le_of_lt lowY fixed.2.2)
    · have again := marked_repeat bad leaf pa hy pb split bl ind sz zv sc cd eq
      have highD := low_surplus uvB lowC
      have pair := (pairBound_apply ihA.1 zv.1 hy eq).2.2.2
      omega
  · omega

end FoolsSolitaire
