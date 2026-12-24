module

public import LeanPractice.FoolsSolitaire.Leaf.SiblingTwo

/-! # Paired scores for sibling leaves -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S D : Finset V} {x y s : V}

private theorem sibling_fixed (ind : Independent G D D) :
    Earn G D ∅ (2 * alpha G D) := by
  have eq := le_antisymm (alpha_le (G := G) (S := D)
    fun _ hi => Finset.card_le_card hi.1) ind.card_le_alpha
  rw [eq]
  simpa [pegs] using earn_fixed (G := G) (D := D) (H := ∅)
    (Finset.empty_subset _) (by simpa [pegs] using ind)

private theorem sibling_peg (G : SimpleGraph V) (x : V) :
    Earn G {x} ∅ 2 ∧ alpha G {x} = 1 := by
  have ind : Independent G {x} {x} := by simp [Independent]
  have eq : alpha G {x} = 1 :=
    le_antisymm (alpha_le fun _ hi => by simpa using Finset.card_le_card hi.1)
      (by simpa using ind.card_le_alpha)
  exact ⟨by simpa [eq] using sibling_fixed ind, eq⟩

theorem leaf_sibling (bad : BadP G S x y) (lx : LeafAt G S x s)
    (ly : LeafAt G S y s) : False := by
  let D := S \ {x, s, y}
  obtain ⟨hx, hs, xs⟩ := lx.1
  obtain ⟨hy, _, ys⟩ := ly.1
  have xy := bad.ne
  have nx := xs.ne
  have ny := ys.ne
  have sub : D ⊆ S := Finset.sdiff_subset
  have small : {x} ∪ D ⊆ S := by grind
  have split : S \ {x, s} = {y} ∪ D := by ext; grind
  have eq : (S \ {x}) \ {y, s} = D := by ext; grind
  have conn := leaf_delete_connected bad.conn lx
  have leaf : LeafAt G (S \ {x}) y s :=
    ⟨⟨by grind, by grind, ys⟩, fun v hv => ly.2 v (Finset.mem_sdiff.mp hv).1⟩
  have root := (leaf_layout conn leaf).1
  rw [eq] at root
  have away := (leaf_layout bad.conn lx).2.1
  rw [split] at away
  have xd := (apart_union_right.mp away).2
  have yd : Apart G {y} D := apart_subset_right (leaf_layout bad.conn ly).2.1 (by grind)
  have count : alpha G S = 2 + alpha G D := by
    rw [alpha_leaf_exchange lx, split, alpha_apart yd, (sibling_peg G y).2]
    omega
  apply bad.fail
  refine ⟨hx, hy, xy, ?_⟩
  have keep := (sibling_peg G x).1
  by_cases one : (largeParts G D).card = 1
  · obtain ⟨A, L, c, _, ha, sc, edge, _, board, sep, _, ind⟩ := large_one root one
    obtain ⟨part, size⟩ := mem_largeParts.mp ha
    obtain ⟨ac, sa, _⟩ := mem_parts_iff.mp part
    have ca := edge.1
    have cd := sa ca
    have cs := sub cd
    have r := ((below_piece bad.below ac (sa.trans sub) hx
      (by intro h; have := sa h; grind) size).2.1.1 c ca).2
    have i : Step G S {x} {c, s} :=
      opening_step sc.symm xs.symm cs hs (by grind) (by grind) (by grind) (by simp)
        (by ext; simp [jump])
    have ii : Step G S {x, y} {c, s, y} :=
      opening_step sc.symm xs.symm cs hs (by grind) (by grind) (by grind) (by simp)
        (by ext; simp [jump]; grind)
    have rest : Earn G D {c} (2 * f G A {c} + 2 * alpha G L) := by
      rw [board]
      simpa using earn_apart (earn_opt ac (Finset.singleton_subset_iff.mpr ca)
        (by simp)) (sibling_fixed ind) sep
    have first := earn_apart keep (earn_apart (sibling_peg G y).1 rest yd) away
    have a := earn_after i.reach (show {x} ∪ ({y} ∪ D) ⊆ S by grind)
      (by ext; grind) (by grind) first
    have b := earn_after ii.reach small (by ext; grind) (by grind) (earn_apart keep rest xd)
    rw [board, alpha_apart sep] at count
    omega
  have play : Step G S {x} {y, s} :=
    opening_step ys xs.symm hy hs (by grind) (by grind) (by grind) (by simp)
      (by ext; simp [jump])
  by_cases zero : (largeParts G D).card = 0
  · have a := earn_after play.reach small (by ext; grind) (by grind)
      (earn_apart keep (sibling_fixed (large_zero zero).1) xd)
    have b := f_positive G (show WellFormed S {x, y} by unfold WellFormed; grind)
      ⟨s, by unfold pegs; grind⟩
    omega
  have a := rooted_batch_finish bad.below root one xd (by grind) keep play.reach
    (Finset.insert_subset hs small) (by ext; grind) (by grind)
  have start : Reach G S {x, y} {x, y} := .refl (by unfold WellFormed; grind)
  have b := earn_after start (show S \ {x} ⊆ S from Finset.sdiff_subset)
    (by ext; grind) (by grind)
    (earn_opt conn (Finset.singleton_subset_iff.mpr leaf.1.1) (by simp))
  have al := alpha_leaf_exchange leaf
  rw [eq] at al
  by_cases high : alpha G (S \ {x}) ≤ 2 * f G (S \ {x}) {y}
  · omega
  have size : 2 ≤ (S \ {x}).card :=
    Finset.one_lt_card.mpr ⟨y, leaf.1.1, s, leaf.1.2.1, ny⟩
  have pres := (below_piece bad.below conn Finset.sdiff_subset hx (by simp) size).2.1
  have forced := pres.2 y s leaf (lt_of_not_ge high)
  rw [eq] at forced
  exact (leaf_sibling_two bad lx ly forced.1 forced.2).elim

end FoolsSolitaire
