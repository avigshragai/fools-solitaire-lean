module

public import LeanPractice.FoolsSolitaire.Endgame.MarkedContact

/-! # The unique contact beyond the marked leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B : Finset V} {x y c e d q : V}

private theorem marked_exchange_impossible (h : TwoSides G S x y {y} B c)
    (he : e ∈ B \ {c}) (hd : d ∈ B \ {c}) (hq : q ∈ B \ {c})
    (ed : e ≠ d) (eq : e ≠ q) (ce : G.Adj c e) (cd : G.Adj c d)
    (dq : G.Adj d q) : False := by
  obtain ⟨board, total, _, sep, _, _, leaf, _⟩ := marked_base h
  have away := Finset.disjoint_left.mp sep.1 (Finset.mem_singleton_self y)
  have out := (two_sides_layout h).2.2.2.2.2.1.1
  have cb := h.cb
  have ne := h.ctx.bad.ne
  have xc := h.xc
  have first : Step G S {x} {e, c} := by
    apply opening_step ce.symm xc.symm <;> first | grind | rw [jump_eq]; grind
  have second : Step G S {e, c} {q, d, e} := by
    apply opening_step dq.symm cd.symm <;> first | grind | rw [jump_eq]; grind
  have third : Step G S {q, d, e} {x, c, e, q} := by
    apply opening_step xc cd <;> first | grind | rw [jump_eq]; grind
  have other : Step G S {x, y} {y, c, e} := by
    apply opening_step ce.symm xc.symm <;> first | grind | rw [jump_eq]; grind
  have apartY : Apart G {y} (B \ {c}) :=
    ⟨sep.1.mono_right Finset.sdiff_subset,
      fun a ha v hv => sep.2 a ha v (Finset.mem_sdiff.mp hv).1⟩
  have apartX : Apart G {x} (B \ {c}) := by
    refine ⟨by simp [out], ?_⟩
    intro a ha v hv adj
    obtain rfl := Finset.mem_singleton.mp ha
    have := leaf.2 v (by grind) adj
    grind
  have keep (v : V) : Earn G {v} ∅ 2 := by
    simpa [pegs] using earn_fixed (G := G) (D := {v}) (H := ∅)
      (Finset.empty_subset _) (by simp [Independent, pegs])
  obtain ⟨conn, size⟩ := marked_connected h
  have left := earn_apart (keep y)
    (earn_opt (H := {e, q}) conn (by unfold WellFormed; grind) (by simp)) apartY
  have right := earn_apart (keep x)
    (earn_opt conn (Finset.singleton_subset_iff.mpr he) (by simp)) apartX
  rw [Finset.empty_union] at left right
  have gainI := earn_after ((first.reach.tail second).tail third)
    (by grind) (by grind) (by grind) left
  have gainII := earn_after other.reach (by grind) (by grind) (by grind) right
  have sub : B \ {c} ⊆ S := by grind
  have small := below_piece h.ctx.bad.below conn sub (z := c) (by grind) (by simp) size
  have pair := (pairBound_apply small.1 he hq eq).2.2.2
  have count := (marked_forced h).2.1
  exact h.ctx.bad.fail ⟨h.ctx.bad.hx, h.ctx.bad.hy, ne, by omega⟩

theorem marked_unique (h : TwoSides G S x y {y} B c) :
    ∃ u ∈ B \ {c}, G.Adj c u ∧ ∀ v ∈ B \ {c}, G.Adj c v → v = u := by
  obtain ⟨conn, _⟩ := marked_connected h
  have part : B \ {c} ∈ parts G (B \ {c}) :=
    mem_parts_iff.mpr ⟨conn, Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩
  have cb := h.cb
  have root : RootedAt G c (B \ {c}) :=
    ⟨by simp, by rw [show insert c (B \ {c}) = B by grind]; exact (two_sides_layout h).2.2.2.1⟩
  obtain ⟨u, hu, cu⟩ := (rooted_iff.mp root).2 _ part
  refine ⟨u, hu, cu, ?_⟩
  intro v hv cv
  by_contra vu
  have large : 3 ≤ (B \ {c}).card := by
    have low := (marked_contact_low h hu cu).2
    have pos := f_positive (S := B \ {c}) (H := {u}) G
      (Finset.singleton_subset_iff.mpr hu) ⟨v, by simp [pegs, hv, vu]⟩
    have bound : alpha G (B \ {c}) ≤ (B \ {c}).card :=
      alpha_le fun _ hi => Finset.card_le_card hi.1
    omega
  rcases contact_exchange conn large hv hu vu with ⟨q, hq, qv, uq⟩ | ⟨q, hq, qu, vq⟩
  · exact marked_exchange_impossible h hv hu hq vu qv.symm cv cu uq
  · exact marked_exchange_impossible h hu hv hq (Ne.symm vu) qu.symm cu cv vq

end FoolsSolitaire
