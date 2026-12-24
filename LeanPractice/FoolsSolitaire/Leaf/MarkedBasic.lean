module

public import LeanPractice.FoolsSolitaire.Leaf.Repair

/-! # Openings at a leaf with a marked component -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L : Finset V} {x y s z v c d : V}

private theorem marked_fixed (ind : Independent G L L) : Earn G L ∅ (2 * L.card) := by
  simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
    (Finset.empty_subset _) (by simpa [pegs] using ind)

private theorem marked_earn {H J : Finset V} {t : V}
    (board : H = A ∪ B ∪ L) (ca : Connected G A) (cb : Connected G B)
    (ab : Apart G A B) (rest : Apart G (A ∪ B) L) (ind : Independent G L L)
    (ja : J ⊆ A) (non : J.Nonempty) (tb : t ∈ B) :
    Earn G H (J ∪ {t}) (2 * f G A J + 2 * f G B {t} + 2 * L.card) := by
  have both := earn_apart (earn_opt ca ja (.inl non))
    (earn_opt cb (Finset.singleton_subset_iff.mpr tb) (.inl (Finset.singleton_nonempty t))) ab
  rw [board]
  simpa only [Finset.union_empty] using earn_apart both (marked_fixed ind) rest

private theorem marked_start {J : Finset V} (leaf : LeafAt G S x s)
    (hz : z ∈ S \ {x, s}) (sz : G.Adj s z) (sub : J ⊆ S \ {x, s}) (free : z ∉ J) :
    Reach G S (insert x J) (insert s (insert z J)) := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have := xs.ne
  refine (opening_step sz.symm xs.symm (Finset.mem_sdiff.mp hz).1 hs
    (Finset.insert_subset hx (sub.trans Finset.sdiff_subset)) (by grind) (by grind)
    (by simp) ?_).reach
  ext
  simp [jump]
  grind

-- The first contact leaves a hole at s. The next two jumps use the other branch.
private theorem marked_three {J : Finset V} (leaf : LeafAt G S x s)
    (board : S \ {x, s} = A ∪ B ∪ L) (ca : Connected G A) (cb : Connected G B)
    (ab : Apart G A B) (rest : Apart G (A ∪ B) L) (ind : Independent G L L)
    (sz : G.Adj s z) (za : z ∈ A) (sc : G.Adj s c) (cd : Edge G B c d)
    (ja : J ⊆ A) (free : z ∉ J) :
    f G A (insert z J) + f G B {d} + L.card ≤ f G S (insert x J) := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have sa : A ⊆ S \ {x, s} := by rw [board]; grind
  have sb : B ⊆ S \ {x, s} := by rw [board]; grind
  have hc := sb cd.1
  have hd := sb cd.2.1
  have hz := sa za
  have first := marked_start leaf hz sz (ja.trans sa) free
  have out := Finset.disjoint_right.mp ab.1
  have co := out cd.1
  have doff := out cd.2.1
  have ne := xs.ne
  have play := first.trans (twoBranchOpening first.wellFormed.2 (by simp)
    ⟨hs, (Finset.mem_sdiff.mp hc).1, sc⟩
    ⟨(Finset.mem_sdiff.mp hc).1, (Finset.mem_sdiff.mp hd).1, cd.2.2⟩
    ⟨hs, hx, xs.symm⟩ (by grind) (by grind) (by grind) (by grind) (by grind))
  have earn := marked_earn board ca cb ab rest ind (Finset.insert_subset za ja)
    (Finset.insert_nonempty z J) cd.2.1
  have score := earn_after play Finset.sdiff_subset
    (by clear * - hz hd ja sa; grind) (by clear * - S x s z d J; grind) earn
  omega

theorem marked_options (bad : BadP G S x y) (leaf : LeafAt G S x s)
    (pa : A ∈ parts G (S \ {x, s})) (hy : y ∈ A)
    (big : B ∈ largeParts G ((S \ {x, s}) \ A))
    (split : (S \ {x, s}) \ A = B ∪ L) (bl : Apart G B L) (ind : Independent G L L)
    (sz : G.Adj s z) (zv : Edge G A z v) (sc : G.Adj s c) (cd : Edge G B c d) :
    f G A {z} + f G B {d} + L.card ≤ f G S {x} ∧
    f G A {v} + f G B {c} + L.card ≤ f G S {x} ∧
    1 + f G A {y} + f G B {c} + L.card ≤ f G S {x, y} := by
  obtain ⟨sa, eq, sep⟩ := part_split pa
  obtain ⟨cb, sb, _⟩ := mem_parts_iff.mp (mem_largeParts.mp big).1
  have ca := (mem_parts_iff.mp pa).1
  have sub := sb.trans (Finset.sdiff_subset : (S \ {x, s}) \ A ⊆ S \ {x, s})
  have ab := apart_subset_right sep sb
  have rest := apart_union_left.mpr ⟨(apart_union_right.mp (split ▸ sep : Apart G A (B ∪ L))).2, bl⟩
  have board : S \ {x, s} = A ∪ B ∪ L := eq.trans (by rw [split, Finset.union_assoc])
  refine ⟨?_, ?_, ?_⟩
  · simpa using marked_three leaf board ca cb ab rest ind sz zv.1 sc cd
      (Finset.empty_subset A) (by simp)
  · rw [add_comm (f G A {v})]
    rw [Finset.union_comm A B] at board rest
    simpa using marked_three leaf board cb ca (apart_symm ab) rest ind sc cd.1 sz zv
      (Finset.empty_subset B) (by simp)
  · obtain ⟨hx, _, xs⟩ := leaf.1
    have sepX := (leaf_layout bad.conn leaf).2.1
    have sing : Independent G {x} {x} := by
      refine ⟨Finset.Subset.refl _, ?_⟩
      intro u hu w hw e
      exact e.ne (by grind)
    have yc := sa hy
    have hc := sub cd.1
    have co := Finset.disjoint_right.mp ab.1 cd.1
    have play := marked_start leaf hc sc (Finset.singleton_subset_iff.mpr yc) (by grind)
    have earn := marked_earn board ca cb ab rest ind (Finset.singleton_subset_iff.mpr hy)
      (Finset.singleton_nonempty y) cd.1
    have all := earn_apart (marked_fixed sing) earn sepX
    rw [Finset.card_singleton, mul_one] at all
    have ne := xs.ne
    have score := earn_after play (by clear * - hx; grind)
      (by clear * - yc hc ne; grind) (by clear * - S x s c y; grind) all
    omega

theorem marked_repeat (_bad : BadP G S x y) (leaf : LeafAt G S x s)
    (pa : A ∈ parts G (S \ {x, s})) (hy : y ∈ A)
    (big : B ∈ largeParts G ((S \ {x, s}) \ A))
    (split : (S \ {x, s}) \ A = B ∪ L) (bl : Apart G B L) (ind : Independent G L L)
    (sz : G.Adj s z) (zv : Edge G A z v) (sc : G.Adj s c) (cd : Edge G B c d) (ne : z ≠ y) :
    f G A {z, y} + f G B {d} + L.card ≤ f G S {x, y} := by
  obtain ⟨sa, eq, sep⟩ := part_split pa
  obtain ⟨cb, sb, _⟩ := mem_parts_iff.mp (mem_largeParts.mp big).1
  have ca := (mem_parts_iff.mp pa).1
  have sub := sb.trans (Finset.sdiff_subset : (S \ {x, s}) \ A ⊆ S \ {x, s})
  have ab := apart_subset_right sep sb
  have rest := apart_union_left.mpr ⟨(apart_union_right.mp (split ▸ sep : Apart G A (B ∪ L))).2, bl⟩
  have board : S \ {x, s} = A ∪ B ∪ L := eq.trans (by rw [split, Finset.union_assoc])
  exact marked_three leaf board ca cb ab rest ind sz zv.1 sc cd
    (Finset.singleton_subset_iff.mpr hy) (by simpa using ne)

end FoolsSolitaire
