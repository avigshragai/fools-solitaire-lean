module

public import LeanPractice.FoolsSolitaire.Bridges.Adjacent
public import LeanPractice.FoolsSolitaire.Branch.Split

/-! # A marked leaf next to the first hole -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B : Finset V} {x y c : V}

theorem marked_base (h : TwoSides G S x y {y} B c) :
    S = insert y (insert x B) ∧ alpha G S = 1 + alpha G B ∧
    LeafAt G S y x ∧ Apart G {y} B ∧ Connected G (insert x B) ∧
    insert x B ⊂ S ∧ LeafAt G (insert x B) x c ∧
    2 ≤ (insert x B).card ∧ (insert x B).card < S.card := by
  obtain ⟨split, sep, _, _, _, root, _, _, _, _, _, _, conn, leaf, size, lt⟩ :=
    two_sides_layout h
  have hx := h.ctx.bad.hx
  have out := root.1
  have away := Finset.disjoint_left.mp sep.1 (Finset.mem_singleton_self y)
  have board : S = insert y (insert x B) := by
    calc
      S = insert x (S \ {x}) := by grind
      _ = insert y (insert x B) := by rw [split]; grind
  have mark : LeafAt G S y x := by
    refine ⟨⟨h.ctx.bad.hy, hx, h.xy.symm⟩, ?_⟩
    intro u hu e
    have ub := sep.2 y (Finset.mem_singleton_self y) u
    have := e.ne
    grind
  refine ⟨board, ?_, mark, sep, conn, ?_, leaf, size, lt⟩
  · rw [alpha_leaf_exchange mark, show S \ {y, x} = B by grind]
  · have := h.ctx.bad.ne
    exact ⟨by grind, by grind⟩

theorem marked_low (h : TwoSides G S x y {y} B c) :
    2 * f G S {x} = alpha G B ∧ 2 * f G S {x, y} = alpha G B := by
  obtain ⟨board, total, _, sep, conn, sub, leaf, size, lt⟩ := marked_base h
  have bad := h.ctx.bad
  have first : alpha G B ≤ 2 * f G S {x} := by
    have := (h.ctx.pre.1 x bad.hx).2
    omega
  have small := (bad.below _ sub.1 conn size lt).2.2.2.1 x c leaf
  obtain ⟨_, _, _, _, _, root, _⟩ := two_sides_layout h
  have out := root.1
  rw [show insert x B \ {x} = B by grind] at small
  -- Freeze y vacant while playing the one-hole game on the smaller board.
  have opt := earn_opt conn (Finset.singleton_subset_iff.mpr leaf.1.1)
    (.inl (Finset.singleton_nonempty x))
  have away := Finset.disjoint_left.mp sep.1 (Finset.mem_singleton_self y)
  have ne := bad.ne
  have start : ({x, y} : Finset V) ⊆ S := by grind
  have second : alpha G B ≤ 2 * f G S {x, y} :=
    small.trans (earn_after (.refl start) sub.1 (by grind) (by grind) opt)
  have fail : ¬ alpha G S ≤ f G S {x} + f G S {x, y} :=
    fun win => bad.fail ⟨bad.hx, bad.hy, ne, win⟩
  omega

theorem marked_split (h : TwoSides G S x y {y} B c) :
    ¬ (2 ≤ (largeParts G (B \ {c})).card ∨
      (largeParts G (B \ {c})).card = 1 ∧ ∃ r, {r} ∈ parts G (B \ {c})) := by
  intro split
  obtain ⟨_, sep, _, conn, _, root, size, _⟩ := two_sides_layout h
  obtain ⟨board, _, _, _, _, sub, _⟩ := marked_base h
  have bs : B ⊆ S := (Finset.subset_insert x B).trans sub.1
  have ih : Below G B := fun T incl ct st lt =>
    h.ctx.bad.below T (incl.trans bs) ct st (lt.trans_le (Finset.card_le_card bs))
  obtain ⟨k, ret, score⟩ := split_return B conn size ih h.cb root.1 h.xc split
  have keep : Earn G {y} ∅ 2 := by
    refine ⟨∅, .refl (Finset.empty_subset _), ⟨Finset.sdiff_subset, ?_⟩, by simp [pegs]⟩
    intro u hu v hv e
    simp [pegs] at hu hv
    exact e.ne (hu.trans hv.symm)
  have play := earn_batch (return_keep ret) keep sep (by simp [h.ctx.bad.ne])
  rw [show insert x ({y} ∪ B) = S by grind] at play
  have gain := earn_after_full (.refl (Finset.singleton_subset_iff.mpr h.ctx.bad.hx)) play
  have loss := alpha_delete_one G B c
  have low := (marked_low h).1
  omega

end FoolsSolitaire
