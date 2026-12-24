module

public import LeanPractice.FoolsSolitaire.Bridges.Many

/-! # Reduction to one large unmarked component -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y : V}

theorem bridge_zero (ctx : BridgeCase G S x y A)
    (zero : (largeParts G (off S x A)).card = 0) : False := by
  obtain ⟨split, sep, _, ra, _, nonempty, sum, _⟩ := bridge_layout ctx
  obtain ⟨ind, full, _⟩ := large_zero zero
  have pos := Finset.card_pos.mpr nonempty
  have om : Omissible G S x := by
    by_contra h
    have many := (bridge_compulsory ctx ((compulsory_iff ctx.bad.hx).mpr h)).2.2
    rw [bridge_counts ctx] at many
    split at many <;> omega
  have total : alpha G S = alpha G A + (off S x A).card := by
    rw [← om.alpha_sdiff, sum, full]
  have first := (ctx.pre.1 x ctx.bad.hx).2
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp ctx.part
  have localBound : alpha G A ≤ 2 * f G A {y} + 1 := by
    by_cases big : 2 ≤ A.card
    · have ih := below_piece ctx.bad.below conn (sub.trans Finset.sdiff_subset)
        ctx.bad.hx ra.1 big
      exact (ih.2.1.1 y ctx.mark).2
    · have bound : alpha G A ≤ A.card := alpha_le fun _ hi => Finset.card_le_card hi.1
      omega
  -- Keep x vacant throughout game II, leaving every unmarked peg in place.
  have fixed : Earn G (off S x A) ∅ (2 * (off S x A).card) := by
    simpa [pegs] using earn_fixed (G := G) (D := off S x A) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have opt := earn_opt conn (Finset.singleton_subset_iff.mpr ctx.mark)
    (.inl (Finset.singleton_nonempty y))
  have both := earn_apart opt fixed sep
  rw [← split, Finset.union_empty] at both
  have valid : ({x, y} : Finset V) ⊆ S :=
    Finset.insert_subset ctx.bad.hx (Finset.singleton_subset_iff.mpr ctx.bad.hy)
  have second := earn_after (.refl valid) Finset.sdiff_subset
    (by have := ctx.bad.ne; have := ctx.bad.hy; grind) (by grind) both
  exact ctx.bad.fail ⟨ctx.bad.hx, ctx.bad.hy, ctx.bad.ne, by omega⟩

theorem bridge_exact_one (ctx : BridgeCase G S x y A) :
    (largeParts G (off S x A)).card = 1 := by
  have positive : (largeParts G (off S x A)).card ≠ 0 := bridge_zero ctx
  have small : (largeParts G (off S x A)).card < 2 := lt_of_not_ge (bridge_many ctx)
  omega

end FoolsSolitaire
