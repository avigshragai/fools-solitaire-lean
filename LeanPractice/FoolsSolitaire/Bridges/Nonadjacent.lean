module

public import LeanPractice.FoolsSolitaire.Bridges.Reduce
public import LeanPractice.FoolsSolitaire.Bridges.NonadjacentRows

/-! # The marked vertex must be the bridge contact -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y : V}

theorem bridge_adjacent (ctx : BridgeCase G S x y A) : G.Adj x y := by
  obtain ⟨_, _, _, _, root, _, sum, z, hz, xz, _⟩ := bridge_layout ctx
  by_cases zy : z = y
  · exact zy ▸ xz
  obtain ⟨B, L, _, _, big, _, _, _, split, sep, _, ind⟩ :=
    large_one root (bridge_exact_one ctx)
  obtain ⟨c, t, budget⟩ := bridge_budget ctx big
  have size : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨z, hz, y, ctx.mark, zy⟩
  obtain ⟨w, hw, zw⟩ := connected_neighbor (mem_parts_iff.mp ctx.part).1 size hz
  have score : alpha G A + f G B {c} + f G B {t} + 2 * L.card ≤
      f G S {x} + f G S {x, y} := by
    by_cases wy : w = y
    · subst w
      exact nonadjacent_mixed ctx split big sep ind budget hz xz zy zw
    · obtain ⟨repeatC, repeatT⟩ :=
        nonadjacent_repeat ctx split big sep ind budget hz xz zy hw zw.symm wy
      -- The better repeated schedule covers the sum of the two branch scores.
      omega
  exfalso
  apply ctx.bad.fail
  refine ⟨ctx.bad.hx, ctx.bad.hy, ctx.bad.ne, ?_⟩
  rw [split, alpha_apart sep] at sum
  have leaves : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  by_cases om : Omissible G S x
  · rw [← om.alpha_sdiff]
    have base := budget.2.2.1
    omega
  · have comp := (compulsory_iff ctx.bad.hx).mpr om
    rw [alpha_delete_compulsory comp]
    have bonus := budget.2.2.2 comp
    omega

end FoolsSolitaire
