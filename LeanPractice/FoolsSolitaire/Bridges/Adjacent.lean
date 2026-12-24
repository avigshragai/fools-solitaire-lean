module

public import LeanPractice.FoolsSolitaire.Bridges.Nonadjacent
public import LeanPractice.FoolsSolitaire.Bridges.ExtraLeaf

/-! # The two sides of the adjacent opening -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B : Finset V} {x y c : V}

structure TwoSides (G : SimpleGraph V) (S : Finset V) (x y : V) (A B : Finset V)
    (c : V) : Prop where
  ctx : BridgeCase G S x y A
  xy : G.Adj x y
  only : off S x A = B
  big : B ∈ largeParts G (off S x A)
  cb : c ∈ B
  xc : G.Adj x c

theorem bridge_two_sides (ctx : BridgeCase G S x y A) :
    ∃ B c, TwoSides G S x y A B c := by
  have xy := bridge_adjacent ctx
  obtain ⟨_, _, _, _, root, _⟩ := bridge_layout ctx
  obtain ⟨B, L, c, t, big, xc, edge, _, split, sep, _, ind⟩ :=
    large_one root (bridge_exact_one ctx)
  refine ⟨B, c, ctx, xy, ?_, big, edge.1, xc⟩
  have empty : ¬ L.Nonempty := by
    intro extra
    by_cases size : 2 ≤ A.card
    · exact extra_leaf_large ctx xy split big xc edge sep ind extra size
    have single : A = {y} := by
      ext u
      rw [Finset.mem_singleton]
      exact ⟨fun hu => by
        by_contra ne
        exact size (Finset.one_lt_card.mpr ⟨u, hu, y, ctx.mark, ne⟩),
        fun h => h.symm ▸ ctx.mark⟩
    subst A
    exact extra_leaf_singleton ctx xy split big xc edge sep ind extra
  simpa [Finset.not_nonempty_iff_eq_empty.mp empty] using split

theorem two_sides_layout (h : TwoSides G S x y A B c) :
    S \ {x} = A ∪ B ∧ Apart G A B ∧ Connected G A ∧ Connected G B ∧
    RootedAt G x A ∧ RootedAt G x B ∧ 2 ≤ B.card ∧
    alpha G (S \ {x}) = alpha G A + alpha G B ∧ x ∉ A ∪ B ∧
    (∀ u ∈ S, G.Adj x u ↔ u = y ∨ u = c) ∧
    (∀ u ∈ A, G.Adj x u → u = y) ∧ (∀ u ∈ B, G.Adj x u → u = c) ∧
    Connected G (insert x B) ∧ LeafAt G (insert x B) x c ∧
    2 ≤ (insert x B).card ∧ (insert x B).card < S.card := by
  obtain ⟨split, sep, _, ra, rb, _, sum, z, _, _, uniqueA⟩ := bridge_layout h.ctx
  rw [h.only] at split sep rb sum
  obtain ⟨part, size⟩ := mem_largeParts.mp h.big
  obtain ⟨_, out, sub, d, _, _, uniqueB, _⟩ := bridge_unmarked h.ctx part
  have left : ∀ u ∈ A, G.Adj x u → u = y :=
    fun u hu e => (uniqueA u hu e).trans (uniqueA y h.ctx.mark h.xy).symm
  have right : ∀ u ∈ B, G.Adj x u → u = c :=
    fun u hu e => (uniqueB u hu e).trans (uniqueB c h.cb h.xc).symm
  refine ⟨split, sep, (mem_parts_iff.mp h.ctx.part).1, (mem_parts_iff.mp part).1,
    ra, rb, size, sum, by rw [← split]; simp, ?_, left, right, rb.2, ?_, ?_, ?_⟩
  · intro u hu
    constructor
    · intro e
      have mem : u ∈ A ∪ B := by
        rw [← split]
        exact Finset.mem_sdiff.mpr ⟨hu, by simpa using e.symm.ne⟩
      exact (Finset.mem_union.mp mem).imp (fun ha => left u ha e) (fun hb => right u hb e)
    · rintro (rfl | rfl)
      · exact h.xy
      · exact h.xc
  · refine ⟨⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h.cb, h.xc⟩, ?_⟩
    intro u hu e
    exact right u ((Finset.mem_insert.mp hu).resolve_left e.symm.ne) e
  · exact size.trans (Finset.card_le_card (Finset.subset_insert _ _))
  · apply Finset.card_lt_card
    refine ⟨Finset.insert_subset h.ctx.bad.hx sub.1, fun back => ?_⟩
    exact out ((Finset.mem_insert.mp (back h.ctx.bad.hy)).resolve_left h.xy.symm.ne)

end FoolsSolitaire
