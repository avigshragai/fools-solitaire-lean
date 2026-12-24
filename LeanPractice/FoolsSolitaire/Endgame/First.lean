module

public import LeanPractice.FoolsSolitaire.Bridges.Adjacent

/-! # The opening and remaining target for two nonsingleton sides -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B : Finset V} {x y c : V}

theorem two_sides_first (h : TwoSides G S x y A B c) (size : 2 ≤ A.card) :
    alpha G S ≤ 2 * f G S {x} := by
  obtain ⟨split, sep, ca, cb, ra, rb, _, sum, _⟩ := two_sides_layout h
  obtain ⟨t, _, ct, base, bonus⟩ := bridge_budget_at h.ctx h.big h.cb h.xc
  obtain ⟨w, hw, yw⟩ := connected_neighbor ca size h.ctx.mark
  have edge : Edge G A y w := ⟨h.ctx.mark, hw, yw⟩
  have sub := (mem_parts_iff.mp h.ctx.part).2.1.trans Finset.sdiff_subset
  have ih := below_piece h.ctx.bad.below ca sub h.ctx.bad.hx ra.1 size
  have left := (letters_edge ca ih.1 edge).1
  -- Both schedules return x vacant, so their endpoints score on all of S.
  have finish : ∀ {n}, Batch G x (A ∪ B) n → n ≤ 2 * f G S {x} := by
    intro n batch
    rw [← split] at batch
    obtain ⟨_, K, play, hole, ind, score⟩ := batch
    have restore : insert x (S \ {x}) = S := by have := h.ctx.bad.hx; grind
    rw [restore] at play
    have eq : pegs (S \ {x}) K = pegs S K := by unfold pegs; grind
    rw [eq] at ind score
    exact earn_after_full (.refl play.wellFormed.1)
      ⟨K, play, ⟨Finset.sdiff_subset, ind.2⟩, score⟩
  have ab := finish (pair_batch_score ca cb sep.1 sep.2 ra.1 rb.1 h.xy h.xc edge h.cb)
  have rev := pair_batch_score cb ca sep.1.symm
    (fun v hv u hu e => sep.2 u hu v hv e.symm) rb.1 ra.1 h.xc h.xy ct h.ctx.mark
  rw [Finset.union_comm] at rev
  have ba := finish rev
  by_cases om : Omissible G S x
  · have := om.alpha_sdiff
    omega
  · have extra := bonus ((compulsory_iff h.ctx.bad.hx).mpr om)
    have := alpha_delete_one G S x
    omega

theorem two_sides_target (h : TwoSides G S x y A B c) (size : 2 ≤ A.card)
    (second : alpha G (A \ {y}) + alpha G B ≤ 2 * f G S {x, y}) : False := by
  obtain ⟨_, _, _, _, _, _, _, sum, _⟩ := two_sides_layout h
  have bound : alpha G S ≤ alpha G (A \ {y}) + alpha G B + 1 := by
    by_cases om : Omissible G S x
    · have := om.alpha_sdiff
      have loss := alpha_delete_one G A y
      omega
    · have comp := (compulsory_iff h.ctx.bad.hx).mpr om
      have keep := (compulsory_contact_omissible comp h.ctx.part h.ctx.mark h.xy).alpha_sdiff
      have := alpha_delete_compulsory comp
      omega
  have first := two_sides_first h size
  exact h.ctx.bad.fail ⟨h.ctx.bad.hx, h.ctx.bad.hy, h.ctx.bad.ne, by omega⟩

end FoolsSolitaire
