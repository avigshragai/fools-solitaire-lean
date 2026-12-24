module

public import LeanPractice.FoolsSolitaire.Endgame.MarkedBase

/-! # Contacts beyond the marked leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B : Finset V} {x y c u : V}

-- After ucx the holes y and c isolate the peg at x throughout the continuation.
private theorem marked_keep (h : TwoSides G S x y {y} B c)
    (hu : u ∈ B \ {c}) (cu : G.Adj c u) {n : ℕ}
    (play : Earn G (B \ {c}) {u} n) : 2 + n ≤ 2 * f G S {x, y} := by
  obtain ⟨board, _, _, sep, _, _, leaf, _⟩ := marked_base h
  have away := Finset.disjoint_left.mp sep.1 (Finset.mem_singleton_self y)
  have out := (two_sides_layout h).2.2.2.2.2.1.1
  have cb := h.cb
  have ne := h.ctx.bad.ne
  have step : Step G S {x, y} {u, c, y} :=
    opening_step cu.symm h.xc.symm (by grind) (by grind) (by grind)
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
  have apart : Apart G {x} (B \ {c}) := by
    refine ⟨by simp [out], ?_⟩
    intro a ha v hv e
    obtain rfl := Finset.mem_singleton.mp ha
    have := leaf.2 v (by grind) e
    grind
  have keep : Earn G {x} ∅ 2 := by
    simpa [pegs] using earn_fixed (G := G) (D := {x}) (H := ∅)
      (Finset.empty_subset _) (by simp [Independent, pegs])
  have finish := earn_apart keep play apart
  rw [Finset.empty_union] at finish
  exact earn_after step.reach (by grind) (by grind) (by grind) finish

private theorem marked_nonzero (h : TwoSides G S x y {y} B c)
    (root : RootedAt G c (B \ {c})) (size : 2 ≤ B.card) :
    (largeParts G (B \ {c})).card ≠ 0 := by
  intro zero
  obtain ⟨ind, _, contacts⟩ := large_zero zero
  have pos : 0 < (B \ {c}).card := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h.cb]
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp pos
  have cd := contacts c root d hd
  have leaf : LeafAt G B d c := by
    refine ⟨⟨(Finset.mem_sdiff.mp hd).1, h.cb, cd.symm⟩, ?_⟩
    intro v hv e
    by_contra ne
    exact ind.2 d hd v (by simp [hv, ne]) e
  have rest := ind.sdiff {d}
  have count : alpha G B = (B \ {c}).card := by
    rw [alpha_leaf_exchange leaf, show B \ {d, c} = (B \ {c}) \ {d} by grind]
    have eq := le_antisymm (alpha_le fun _ hi => Finset.card_le_card hi.1) rest.card_le_alpha
    rw [eq, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hd]
    omega
  have fixed := earn_fixed (G := G) (D := B \ {c}) (H := {d})
    (Finset.singleton_subset_iff.mpr hd) ⟨Finset.sdiff_subset, rest.2⟩
  have gain := marked_keep h hd cd fixed
  rw [pegs, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hd] at gain
  have low := (marked_low h).2
  omega

theorem marked_connected (h : TwoSides G S x y {y} B c) :
    Connected G (B \ {c}) ∧ 2 ≤ (B \ {c}).card := by
  obtain ⟨_, _, _, conn, _, _, size, _⟩ := two_sides_layout h
  have cb := h.cb
  have root : RootedAt G c (B \ {c}) :=
    ⟨by simp, by rwa [show insert c (B \ {c}) = B by grind]⟩
  have nz := marked_nonzero h root size
  have split := marked_split h
  have one : (largeParts G (B \ {c})).card = 1 := by omega
  have allLarge : parts G (B \ {c}) = largeParts G (B \ {c}) := by
    ext A
    refine ⟨fun ha => mem_largeParts.mpr ⟨ha, ?_⟩, fun ha => (mem_largeParts.mp ha).1⟩
    have pos := Finset.card_pos.mpr (mem_parts_iff.mp ha).1.1
    by_contra small
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    exact split (.inr ⟨one, r, ha⟩)
  obtain ⟨A, eq⟩ := Finset.card_eq_one.mp one
  have cover := carrier_parts G (B \ {c})
  rw [allLarge, eq] at cover
  have same : A = B \ {c} := by simpa [carrier] using cover
  have big : B \ {c} ∈ largeParts G (B \ {c}) := by rw [eq, same]; simp
  obtain ⟨part, bound⟩ := mem_largeParts.mp big
  exact ⟨(mem_parts_iff.mp part).1, bound⟩

theorem marked_contact_low (h : TwoSides G S x y {y} B c)
    (hu : u ∈ B \ {c}) (cu : G.Adj c u) :
    1 + f G (B \ {c}) {u} ≤ f G S {x, y} ∧
    2 * f G (B \ {c}) {u} < alpha G (B \ {c}) := by
  have gain := marked_keep h hu cu (earn_opt (marked_connected h).1
    (Finset.singleton_subset_iff.mpr hu) (.inl (Finset.singleton_nonempty u)))
  have low := (marked_low h).2
  have loss := alpha_delete_one G B c
  omega

theorem marked_forced (h : TwoSides G S x y {y} B c) :
    Compulsory G B c ∧ alpha G B = 1 + alpha G (B \ {c}) ∧
    ∀ u ∈ B \ {c}, G.Adj c u → Omissible G (B \ {c}) u := by
  obtain ⟨conn, size⟩ := marked_connected h
  have part : B \ {c} ∈ parts G (B \ {c}) :=
    mem_parts_iff.mpr ⟨conn, Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩
  have cb := h.cb
  have bc := (two_sides_layout h).2.2.2.1
  have root : RootedAt G c (B \ {c}) :=
    ⟨by simp, by rwa [show insert c (B \ {c}) = B by grind]⟩
  obtain ⟨u, hu, cu⟩ := (rooted_iff.mp root).2 _ part
  have board := (marked_base h).1
  have sub : B \ {c} ⊆ S := by grind
  have small := below_piece h.ctx.bad.below conn sub (z := c) (by grind) (by simp) size
  have bound := (small.2.1.1 u hu).2
  have gain := (marked_contact_low h hu cu).1
  have low := (marked_low h).2
  have forced : Compulsory G B c := by
    apply (compulsory_iff cb).mpr
    intro om
    have := om.alpha_sdiff
    omega
  exact ⟨forced, alpha_delete_compulsory forced,
    fun _ hv cv => compulsory_contact_omissible forced part hv cv⟩

end FoolsSolitaire
