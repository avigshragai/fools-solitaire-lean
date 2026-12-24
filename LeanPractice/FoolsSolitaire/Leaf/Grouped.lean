module

public import LeanPractice.FoolsSolitaire.Leaf.MarkedRepair

/-! # Grouping the remaining components at a leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A D J : Finset V} {x s y z v w : V}

-- The jump fills x, which stays occupied while the batch returns s vacant.
private theorem grouped_contact (leaf : LeafAt G S x s) (ca : Connected G A)
    (split : S \ {x, s} = A ∪ D) (sep : Apart G A D)
    (away : Apart G {x} (S \ {x, s})) (batch : Batch G s D (alpha G D))
    (za : z ∈ A) (sz : G.Adj s z) (sub : J ⊆ A) (free : z ∉ J) :
    2 + 2 * f G A (insert z J) + alpha G D ≤ 2 * f G S (insert x J) := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have ne := xs.ne
  have sa : A ⊆ S \ {x, s} := by rw [split]; grind
  have hz := sa za
  have sj : s ∉ J := fun h => (Finset.mem_sdiff.mp (sa (sub h))).2 (by simp)
  have play : Reach G S (insert x J) (insert s (insert z J)) := by
    refine (opening_step sz.symm xs.symm (Finset.mem_sdiff.mp hz).1 hs
      (Finset.insert_subset hx ((sub.trans sa).trans Finset.sdiff_subset))
      (by grind) (by simp [ne.symm, sj]) (by simp) ?_).reach
    ext
    simp [jump]
    grind
  rw [split, apart_union_right] at away
  have keep : Earn G {x} ∅ 2 := by
    have ind : Independent G {x} {x} := by
      refine ⟨Finset.Subset.refl _, ?_⟩
      intro u hu t ht e
      exact e.ne (by grind)
    simpa [pegs] using earn_fixed (G := G) (D := {x}) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have both := earn_apart keep (earn_opt ca (Finset.insert_subset za sub)
    (.inl (Finset.insert_nonempty _ _))) away.1
  rw [Finset.empty_union] at both
  have total := earn_batch batch both (apart_union_left.mpr ⟨away.2, sep⟩) (by grind)
  have board : insert s (({x} : Finset V) ∪ A ∪ D) = S := by
    rw [Finset.union_assoc, ← split]
    ext
    grind
  rw [board] at total
  exact earn_after_full play total

private theorem grouped_path (leaf : LeafAt G S x s) (ca : Connected G A)
    (split : S \ {x, s} = A ∪ D) (sep : Apart G A D)
    (batch : Batch G s D (alpha G D)) (ya : y ∈ A) (va : v ∈ A) (wa : w ∈ A)
    (sy : G.Adj s y) (yv : G.Adj y v) (vw : G.Adj v w) (yw : y ≠ w) :
    2 * f G A {y, w} + alpha G D ≤ 2 * f G S {x, y} := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have sa : A ⊆ S \ {x, s} := by rw [split]; grind
  have hy := sa ya
  have hv := sa va
  have hw := sa wa
  have := xs.ne
  have := yv.ne
  have first : Step G S {x, y} {x, w, v} :=
    opening_step vw.symm yv.symm (by grind) (by grind) (by grind) (by grind)
      (by grind) (by simp) (by ext; simp [jump]; grind)
  have second : Step G S {x, w, v} {x, y, w, s} :=
    opening_step sy yv hs (by grind) first.wellFormed.2 (by grind) (by grind)
      (by simp) (by ext; simp [jump]; grind)
  have earn := earn_opt ca (Finset.insert_subset ya (Finset.singleton_subset_iff.mpr wa))
    (.inl (by simp))
  have total := earn_batch batch earn sep (by grind)
  rw [← split] at total
  exact earn_after (first.reach.tail second) (Finset.insert_subset hs Finset.sdiff_subset)
    (by grind) (by grind) total

private theorem grouped_fixed (bad : BadP G S x y) (leaf : LeafAt G S x s)
    (sa : A ⊆ S \ {x, s}) (ya : y ∈ A) (sep : Apart G A ((S \ {x, s}) \ A))
    (root : RootedAt G s ((S \ {x, s}) \ A))
    (only : ∀ z ∈ A, G.Adj s z → z = y) (ind : Independent G (A \ {y}) (A \ {y})) :
    2 * (A.card - 1) + alpha G ((S \ {x, s}) \ A) ≤ 2 * f G S {x, y} := by
  let M := S \ A
  let D := (S \ {x, s}) \ A
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have ne := xs.ne
  have xm : x ∈ M := by unfold M; grind
  have sm : s ∈ M := by unfold M; grind
  have sub : M ⊆ S := Finset.sdiff_subset
  have board : M = insert x (insert s D) := by unfold M D; ext; grind
  have conn : Connected G M := by
    rw [board]
    suffices RootedAt G x (insert s D) from this.2
    refine rooted_iff.mpr ⟨by unfold D; grind, ?_⟩
    intro B pb
    obtain ⟨cb, closed⟩ := mem_parts_iff.mp pb
    rw [closed_eq_of_connected root.2 closed cb.1]
    exact ⟨s, by simp, xs⟩
  have lm : LeafAt G M x s := ⟨⟨xm, sm, xs⟩, fun u hu => leaf.2 u (sub hu)⟩
  have al := alpha_leaf_exchange lm
  have del : M \ {x, s} = D := by unfold M D; ext; grind
  rw [del] at al
  have size : 2 ≤ M.card := by
    have h := Finset.card_le_card (Finset.insert_subset xm (Finset.singleton_subset_iff.mpr sm))
    simpa [ne] using h
  have r := ((below_piece bad.below conn sub bad.hy (by simp [M, ya]) size).2.1.1 x xm).2
  have apart : Apart G M (A \ {y}) := by
    refine ⟨Finset.disjoint_left.mpr (by unfold M; grind), ?_⟩
    intro u hu t ht e
    obtain ⟨ta, out⟩ := Finset.mem_sdiff.mp ht
    have th := sa ta
    rw [board] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · have := leaf.2 t (Finset.mem_sdiff.mp th).1 e
      grind
    rcases Finset.mem_insert.mp hu with rfl | ud
    · exact out (Finset.mem_singleton.mpr (only t ta e))
    exact sep.2 t ta u ud e.symm
  have keep : Earn G (A \ {y}) ∅ (2 * (A.card - 1)) := by
    simpa [pegs, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ya)] using
      earn_fixed (G := G) (D := A \ {y}) (H := ∅) (Finset.empty_subset _)
        (by simpa [pegs] using ind)
  have total := earn_apart (earn_opt conn (Finset.singleton_subset_iff.mpr xm)
    (.inl (Finset.singleton_nonempty x))) keep apart
  have play : Reach G S {x, y} {x, y} :=
    .refl (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr bad.hy))
  have score := earn_after play (Finset.union_subset sub (Finset.sdiff_subset.trans
    (sa.trans Finset.sdiff_subset))) (by unfold M at *; grind) (by unfold M; grind) total
  change 2 * (A.card - 1) + alpha G D ≤ _
  omega

theorem leaf_grouped (bad : BadP G S x y) (leaf : LeafAt G S x s)
    (big : A ∈ largeParts G (S \ {x, s})) (hy : y ∈ A)
    (count : (largeParts G ((S \ {x, s}) \ A)).card ≠ 1) : False := by
  obtain ⟨root, away, _, al⟩ := leaf_layout bad.conn leaf
  obtain ⟨pa, size⟩ := mem_largeParts.mp big
  obtain ⟨ca, sa, _⟩ := mem_parts_iff.mp pa
  obtain ⟨split, sep, rest, _⟩ := large_peel root big
  have batch := rooted_batch bad.below leaf.1.2.1
    (Finset.sdiff_subset.trans Finset.sdiff_subset) rest count
  have pair := (below_piece bad.below ca (sa.trans Finset.sdiff_subset) bad.hx
    (fun h => (Finset.mem_sdiff.mp (sa h)).2 (by simp)) size).1
  have first (z : V) (za : z ∈ A) (sz : G.Adj s z) :
      2 + 2 * f G A {z} + alpha G ((S \ {x, s}) \ A) ≤ 2 * f G S {x} := by
    simpa using grouped_contact leaf ca split sep away batch za sz
      (Finset.empty_subset A) (by simp)
  apply bad.fail
  refine ⟨bad.hx, bad.hy, bad.ne, ?_⟩
  rw [al, split, alpha_apart sep]
  by_cases other : ∃ z ∈ A, G.Adj s z ∧ z ≠ y
  · obtain ⟨z, za, sz, zy⟩ := other
    have i := first z za sz
    have ii := grouped_contact leaf ca split sep away batch za sz
      (Finset.singleton_subset_iff.mpr hy) (by simpa using zy)
    have := (pairBound_apply pair za hy zy).2.2.2
    omega
  have only : ∀ z ∈ A, G.Adj s z → z = y := by
    intro z za sz
    exact Classical.byContradiction fun ne => other ⟨z, za, sz, ne⟩
  obtain ⟨z, za, sz⟩ := (rooted_iff.mp root).2 A pa
  have sy : G.Adj s y := only z za sz ▸ sz
  have i := first y hy sy
  rcases marked_path_or_fixed ca size hy with ⟨v, va, w, wa, _, yw, _, yv, vw⟩ | ⟨ind, eq, bound⟩
  · have ii := grouped_path leaf ca split sep batch hy va wa sy yv vw yw
    have := (pairBound_apply pair hy wa yw).2.2.2
    omega
  · have ii := grouped_fixed bad leaf sa hy sep rest only ind
    omega

end FoolsSolitaire
