module

public import LeanPractice.FoolsSolitaire.Leaf.Repair

/-! # Repairing a marked opening at a leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L : Finset V} {x s y v w c d : V}

theorem marked_path_or_fixed (conn : Connected G A) (size : 2 ≤ A.card) (hy : y ∈ A) :
    (∃ v ∈ A, ∃ w ∈ A, y ≠ v ∧ y ≠ w ∧ v ≠ w ∧ G.Adj y v ∧ G.Adj v w) ∨
    (Independent G (A \ {y}) (A \ {y}) ∧ f G A {y} = A.card - 1 ∧
      alpha G A ≤ 2 * f G A {y}) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro noPath
  let N := A.filter fun u => u = y ∨ G.Adj y u
  have all : N = A := by
    by_contra proper
    have center : y ∈ N := by simp [N, hy]
    obtain ⟨u, hu, t, ht, out, ut⟩ :=
      conn.2 N (Finset.filter_subset _ _) ⟨y, center⟩ proper
    have outside : ¬ (t = y ∨ G.Adj y t) := fun h => out (Finset.mem_filter.mpr ⟨ht, h⟩)
    obtain ⟨ua, rfl | yu⟩ := Finset.mem_filter.mp hu
    · exact outside (.inr ut)
    exact noPath ⟨u, ua, t, ht, yu.ne, fun e => outside (.inl e.symm), ut.ne, yu, ut⟩
  have ind : Independent G (A \ {y}) (A \ {y}) := by
    refine ⟨Finset.Subset.refl _, ?_⟩
    intro u hu t ht ut
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hu ht
    have un : u ∈ N := all.symm ▸ hu.1
    have yu := (Finset.mem_filter.mp un).2.resolve_left hu.2
    exact noPath ⟨u, hu.1, t, ht.1, yu.ne, Ne.symm ht.2, ut.ne, yu, ut⟩
  have valid := Finset.singleton_subset_iff.mpr hy
  have fixed : Independent G A (pegs A {y}) := ⟨Finset.sdiff_subset, ind.2⟩
  have score := (fixed.terminal valid).f_eq
  rw [pegs, Finset.card_sdiff_of_subset valid, Finset.card_singleton] at score
  have bound : alpha G A ≤ A.card := alpha_le fun _ h => Finset.card_le_card h.1
  exact ⟨ind, score, by omega⟩

private theorem repaired_prefix (leaf : LeafAt G S x s)
    (hy : y ∈ S \ {x, s}) (hv : v ∈ S \ {x, s}) (hw : w ∈ S \ {x, s})
    (hc : c ∈ S \ {x, s}) (hd : d ∈ S \ {x, s})
    (sy : G.Adj s y) (yv : G.Adj y v) (vw : G.Adj v w) (yw : y ≠ w)
    (sc : G.Adj s c) (cd : G.Adj c d) (cy : c ≠ y) (cw : c ≠ w)
    (dy : d ≠ y) (dw : d ≠ w) :
    Reach G S {x, y} {x, y, w, c, d} := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have := xs.ne
  have := yv.ne
  have first : Step G S {x, y} {x, w, v} :=
    opening_step vw.symm yv.symm (by grind) (by grind) (by grind) (by grind)
      (by grind) (by simp) (by ext; simp [jump]; grind)
  have second : Step G S {x, w, v} {x, y, w, s} :=
    opening_step sy yv hs (by grind) first.wellFormed.2 (by grind) (by grind)
      (by simp) (by ext; simp [jump]; grind)
  exact (first.reach.tail second).tail (opening_step cd.symm sc.symm (by grind)
    (by grind) second.wellFormed.2 (by grind) (by grind) (by simp)
    (by ext; simp [jump]; grind))

theorem marked_repaired (_bad : BadP G S x y) (leaf : LeafAt G S x s)
    (pa : A ∈ parts G (S \ {x, s})) (ya : y ∈ A) (sy : G.Adj s y)
    (pb : B ∈ largeParts G ((S \ {x, s}) \ A)) (sc : G.Adj s c) (cd : Edge G B c d)
    (split : (S \ {x, s}) \ A = B ∪ L) (sep : Apart G B L) (ind : Independent G L L)
    (va : v ∈ A) (wa : w ∈ A) (yv : G.Adj y v) (vw : G.Adj v w) (yw : y ≠ w) :
    f G A {y, w} + f G B {c, d} + L.card ≤ f G S {x, y} := by
  obtain ⟨sub, board, apart⟩ := part_split pa
  have b := mem_parts_iff.mp (mem_largeParts.mp pb).1
  obtain ⟨hc, co⟩ := Finset.mem_sdiff.mp (b.2.1 cd.1)
  obtain ⟨hd, doff⟩ := Finset.mem_sdiff.mp (b.2.1 cd.2.1)
  have play := repaired_prefix leaf (sub ya) (sub va) (sub wa) hc hd sy yv vw yw
    sc cd.2.2 (by grind) (by grind) (by grind) (by grind)
  have ea := earn_opt (mem_parts_iff.mp pa).1 (H := {y, w}) (by unfold WellFormed; grind)
    (.inl (by simp))
  have eb := earn_opt b.1 (H := {c, d})
    (Finset.insert_subset cd.1 (Finset.singleton_subset_iff.mpr cd.2.1)) (.inl (by simp))
  have el : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  rw [split] at board apart
  have total := earn_apart ea (earn_apart eb el sep) apart
  rw [← board, Finset.union_empty] at total
  have start : {x, y, w, c, d} ∩ (S \ {x, s}) = ({y, w} : Finset V) ∪ {c, d} := by
    have := sub ya
    have := sub wa
    ext
    grind
  rw [← start] at total
  have score := leaf_repair_earn leaf play (by simp) total
  omega

end FoolsSolitaire
