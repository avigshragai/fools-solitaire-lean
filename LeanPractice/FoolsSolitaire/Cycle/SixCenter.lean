module

public import LeanPractice.FoolsSolitaire.Cycle.SixLayout

/-! # Comparing the two starts in the center of a six-cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A E X Y : Finset V} {x y a b z t : V}

private theorem center_pair (bad : BadP G S x y) (h : Deferred G S x y a b A)
    (part : X ∈ parts G (A ∩ E)) (size : 2 ≤ X.card) : PairBound G X := by
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp part
  have cut : X ⊆ S \ {b} :=
    sub.trans (Finset.inter_subset_left.trans (mem_parts_iff.mp h.part).2.1)
  exact (below_piece bad.below conn (cut.trans Finset.sdiff_subset) h.hb
    (fun hb => (Finset.mem_sdiff.mp (cut hb)).2 (by simp)) size).1

private theorem center_parts (bad : BadP G S x y)
    (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t})
    (py : Y ∈ parts G (A ∩ E)) (hy : y ∈ Y) :
    ∃ X ∈ parts G (A ∩ E), x ∈ X ∧ a ∈ X ∧ z ∈ X ∧ A ∩ E = X ∪ Y := by
  obtain ⟨_, _, _, _, hx, ha, hz, _, _, _, _, _, _, _, meet⟩ := deferred_layout bad h j dis
  obtain ⟨X, px, xx⟩ := part_exists G hx
  obtain ⟨_, sub, close⟩ := mem_parts_iff.mp px
  refine ⟨X, px, xx, close x xx a ha h.xa, close x xx z hz j.xa, ?_⟩
  refine Finset.Subset.antisymm ?_ (Finset.union_subset sub (part_split py).1)
  intro v hv
  obtain ⟨C, pc, vc⟩ := part_exists G hv
  rcases meet C pc with xc | yc
  · have eq := (part_exists_unique G hx).unique ⟨pc, xc⟩ ⟨px, xx⟩
    exact Finset.mem_union_left _ (eq ▸ vc)
  · have eq := (part_exists_unique G ((part_split py).1 hy)).unique ⟨pc, yc⟩ ⟨py, hy⟩
    exact Finset.mem_union_right _ (eq ▸ vc)

theorem six_center_small (bad : BadP G S x y)
    (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t})
    (py : Y ∈ parts G (A ∩ E)) (hy : y ∈ Y) (small : x ∈ Y ∨ Y = {y}) :
    Covers G (A ∩ E) {z} {x} := by
  obtain ⟨X, px, hx, _, hz, board⟩ := center_parts bad h j dis py hy
  have pair := center_pair bad h px (Finset.one_lt_card.mpr ⟨x, hx, z, hz, j.xa.ne⟩)
  have play := near_cover (mem_parts_iff.mp px).1 pair hz hx j.xa.symm.ne (.inl j.xa.symm)
  rw [board]
  by_cases xy : x ∈ Y
  · have eq := (part_exists_unique G ((part_split py).1 xy)).unique ⟨px, hx⟩ ⟨py, xy⟩
    rwa [← eq, Finset.union_self]
  have sep := parts_separated G (A ∩ E) X px Y py (fun e => xy (e ▸ hx))
  have fixed : Covers G Y ∅ ∅ := by
    rw [small.resolve_left xy]
    have ind : Independent G {y} (pegs {y} ∅) := by
      simp only [pegs, Finset.sdiff_empty]
      refine ⟨Finset.Subset.refl _, ?_⟩
      intro u hu v hv adj
      exact adj.ne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
    refine covers_fixed (Finset.empty_subset _) (Finset.empty_subset _) ind ind ?_
    obtain ⟨I, hi⟩ := alpha_attained G {y}
    rw [← hi.2, pegs, Finset.sdiff_empty]
    exact le_trans (Finset.card_le_card hi.1.1) (Nat.le_add_right _ _)
  simpa using covers_apart play fixed sep

theorem six_center_large (bad : BadP G S x y)
    (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t})
    (py : Y ∈ parts G (A ∩ E)) (hy : y ∈ Y) (out : x ∉ Y) (many : Y ≠ {y}) :
    ∃ u ∈ Y, G.Adj y u ∧ Covers G (A ∩ E) {a,z,u} {a,y} := by
  obtain ⟨X, px, hx, ha, hz, board⟩ := center_parts bad h j dis py hy
  have sep := parts_separated G (A ∩ E) X px Y py (fun e => out (e ▸ hx))
  have az : a ≠ z := fun e => Finset.disjoint_left.mp dis
    (by simp : a ∈ ({a,b} : Finset V)) (by simp [e])
  have pair := center_pair bad h px (Finset.one_lt_card.mpr ⟨a, ha, z, hz, az⟩)
  have left := covers_swap (covers_pair (mem_parts_iff.mp px).1 (pairBound_apply pair ha hz az))
  have size : 2 ≤ Y.card := by
    have lt := Finset.card_lt_card
      (show ({y} : Finset V) ⊂ Y from ⟨Finset.singleton_subset_iff.mpr hy,
        fun sub => many (Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr hy))⟩)
    rw [Finset.card_singleton] at lt
    exact lt
  have conn := (mem_parts_iff.mp py).1
  obtain ⟨u, hu, yu⟩ := connected_neighbor conn size hy
  have right := near_cover conn (center_pair bad h py size) hu hy yu.symm.ne (.inl yu.symm)
  refine ⟨u, hu, yu, ?_⟩
  rw [board]
  simpa using covers_apart left right sep

end FoolsSolitaire
