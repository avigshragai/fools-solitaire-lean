module

public import LeanPractice.FoolsSolitaire.Leaf.Repair

/-! # Playing from a leaf and its neighbor with one or two large components -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A L I J : Finset V} {x s u v : V}

private theorem small_piece (ih : Below G S) (hx : x ∈ S)
    (big : A ∈ largeParts G (S \ {x, s})) :
    Connected G A ∧ A ⊆ S \ {x, s} ∧ PairBound G A := by
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  obtain ⟨ca, sub⟩ := mem_parts_iff.mp part
  exact ⟨ca, sub.1, (below_piece ih ca (sub.1.trans Finset.sdiff_subset) hx
    (fun h => (Finset.mem_sdiff.mp (sub.1 h)).2 (by simp)) size).1⟩

private theorem small_starts (leaf : LeafAt G S x s) (sub : A ⊆ S \ {x, s})
    (su : G.Adj s u) (uv : Edge G A u v) :
    Reach G S {x} {u, s} ∧ Reach G S {x, s} {v, u, x} := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have hu := sub uv.1
  have hv := sub uv.2.1
  constructor
  · exact (opening_step su.symm xs.symm (Finset.mem_sdiff.mp hu).1 hs
      (Finset.singleton_subset_iff.mpr hx) (by grind) (by have := xs.ne; grind)
      (by simp) (by ext; simp [jump])).reach
  · exact (opening_step uv.2.2.symm su.symm (Finset.mem_sdiff.mp hv).1
      (Finset.mem_sdiff.mp hu).1 (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hs))
      (by grind) (by grind) (by simp) (by have := xs.ne; ext; simp [jump]; grind)).reach

private theorem small_fixed (ind : Independent G L L) : Earn G L ∅ (2 * L.card) := by
  simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
    (Finset.empty_subset _) (by simpa [pegs] using ind)

private theorem keep_leaf {n : ℕ} (sep : Apart G {x} (S \ {x, s}))
    (hx : x ∈ S) (xs : x ≠ s) (play : Reach G S I (insert s J))
    (sub : J ⊆ S \ {x, s}) (earn : Earn G (S \ {x, s}) J n) :
    2 + n ≤ 2 * f G S I := by
  have ind : Independent G {x} {x} := by
    refine ⟨Finset.Subset.refl _, ?_⟩
    intro a ha b hb e
    exact e.ne (by grind)
  have all := earn_apart (small_fixed ind) earn sep
  rw [Finset.card_singleton, mul_one] at all
  exact earn_after play (by grind) (by grind) (by grind) all

theorem leaf_neighbor_one (conn : Connected G S) (ih : Below G S)
    (leaf : LeafAt G S x s) (one : (largeParts G (S \ {x, s})).card = 1) :
    P G S x s := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  refine ⟨hx, hs, xs.ne, ?_⟩
  obtain ⟨root, sep, _, al⟩ := leaf_layout conn leaf
  obtain ⟨A, L, u, v, big, su, uv, _, split, apart, _, ind⟩ := large_one root one
  obtain ⟨ca, sub, pair⟩ := small_piece ih hx big
  obtain ⟨first, second⟩ := small_starts leaf sub su uv
  have hu := sub uv.1
  have hv := sub uv.2.1
  have left := earn_apart (earn_opt ca (Finset.singleton_subset_iff.mpr uv.1)
    (.inl (Finset.singleton_nonempty u))) (small_fixed ind) apart
  have right := earn_apart (earn_opt ca
    (Finset.insert_subset uv.1 (Finset.singleton_subset_iff.mpr uv.2.1))
    (.inl (Finset.insert_nonempty u {v}))) (small_fixed ind) apart
  rw [← split, Finset.union_empty] at left right
  rw [show ({u, s} : Finset V) = {s, u} by ext; simp [or_comm]] at first
  have i := keep_leaf sep hx xs.ne first (Finset.singleton_subset_iff.mpr hu) left
  have eq : ({v, u, x} : Finset V) ∩ (S \ {x, s}) = {u, v} := by grind
  have ii := leaf_repair_earn leaf second (n := 2 * f G A {u, v} + 2 * L.card)
    (by simp) (by rw [eq]; exact right)
  have bound := (letters_edge ca pair uv).2.1
  have lim : alpha G L ≤ L.card := alpha_le fun _ h => Finset.card_le_card h.1
  rw [al, split, alpha_apart apart]
  omega

theorem leaf_neighbor_two (conn : Connected G S) (ih : Below G S)
    (leaf : LeafAt G S x s) (two : (largeParts G (S \ {x, s})).card = 2) :
    P G S x s := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  refine ⟨hx, hs, xs.ne, ?_⟩
  obtain ⟨root, sep, _, al⟩ := leaf_layout conn leaf
  obtain ⟨A, B, L, u, v, c, d, ha, hb, _, su, uv, sc, cd, _, split, ab, aL, bL, _, ind⟩ :=
    large_two root two
  obtain ⟨ca, sa, pa⟩ := small_piece ih hx ha
  obtain ⟨cb, sb, pb⟩ := small_piece ih hx hb
  obtain ⟨first, second⟩ := small_starts leaf sa su uv
  have hu := sa uv.1
  have hv := sa uv.2.1
  have hc := sb cd.1
  have hd := sb cd.2.1
  have cu := ne_of_mem_of_not_mem cd.1 (Finset.disjoint_left.mp ab.1 uv.1)
  have cv := ne_of_mem_of_not_mem cd.1 (Finset.disjoint_left.mp ab.1 uv.2.1)
  have du := ne_of_mem_of_not_mem cd.2.1 (Finset.disjoint_left.mp ab.1 uv.1)
  have iPlay := first.trans (twoBranchOpening first.wellFormed.2 (by simp)
    ⟨hs, (Finset.mem_sdiff.mp hc).1, sc⟩ ⟨(Finset.mem_sdiff.mp hc).1,
      (Finset.mem_sdiff.mp hd).1, cd.2.2⟩ ⟨hs, hx, xs.symm⟩
    (by grind) (by grind) (by have := xs.ne; grind) (by grind) (by grind))
  have iiPlay : Reach G S {x, s} (insert s ({u, v} ∪ {c})) := by
    refine second.tail (opening_step sc.symm xs.symm (Finset.mem_sdiff.mp hc).1 hs
      second.wellFormed.2 (by grind) (by have := xs.ne; grind) (by simp) ?_)
    ext
    simp [jump]
    grind
  have rest := apart_union_left.mpr ⟨aL, bL⟩
  have left := earn_apart (earn_apart
    (earn_opt ca (Finset.singleton_subset_iff.mpr uv.1) (.inl (Finset.singleton_nonempty u)))
    (earn_opt cb (Finset.singleton_subset_iff.mpr cd.2.1) (.inl (Finset.singleton_nonempty d)))
    ab) (small_fixed ind) rest
  have right := earn_apart (earn_apart
    (earn_opt ca (Finset.insert_subset uv.1 (Finset.singleton_subset_iff.mpr uv.2.1))
      (.inl (Finset.insert_nonempty u {v})))
    (earn_opt cb (Finset.singleton_subset_iff.mpr cd.1) (.inl (Finset.singleton_nonempty c)))
    ab) (small_fixed ind) rest
  rw [← split, Finset.union_empty] at left right
  have i := earn_after iPlay Finset.sdiff_subset
    (by clear * - hu hd; grind) (by clear * - x s S u d; grind) left
  have ii := keep_leaf sep hx xs.ne iiPlay (by grind) right
  have boundA := (letters_edge ca pa uv).2.1
  have boundB := (letters_edge cb pb cd).1
  have lim : alpha G L ≤ L.card := alpha_le fun _ h => Finset.card_le_card h.1
  rw [al, split, alpha_apart rest, alpha_apart ab]
  omega

end FoolsSolitaire
