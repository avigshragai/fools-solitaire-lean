module

public import LeanPractice.FoolsSolitaire.Endgame.ExitFrame
public import LeanPractice.FoolsSolitaire.Prescribed.Extra
public import LeanPractice.FoolsSolitaire.Prescribed.Geometry

/-! # Exiting through a cycle at a low-scoring contact -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B R : Finset V} {x y c u : V}

private theorem cycle_exit_cover (hu : u ∈ R) (conn : Connected G R) (ih : Below G R)
    (low : 2 * f G R {u} < alpha G R) (cycle : TwoAt G R u) :
    ∃ J, Reach G R {u} J ∧ u ∉ J ∧ Covers G R (insert u J) J := by
  obtain ⟨d, w, om, edge, uw, play, K, part, uk, wk, t, tk, dt, tw⟩ :=
    cycle_deletion hu cycle
  obtain ⟨board, sep, keep, root⟩ := rooted_split conn om.1 part
  have count : (largeParts G (off R d K)).card ≠ 1 := by
    intro one
    exact low.not_ge (prescribed_one_extra conn ih om part wk tk tw.symm
      edge.2.2 dt one play)
  obtain ⟨ck, sub, _⟩ := mem_parts_iff.mp part
  have pair := (below_piece ih ck (sub.trans Finset.sdiff_subset) om.1 keep.1
    (Finset.one_lt_card.mpr ⟨u, uk, w, wk, uw⟩)).1 w wk u uk uw.symm
  have ud : u ≠ d := fun e => keep.1 (e ▸ uk)
  refine ⟨{d, w}, play, by simp [ud, uw], ?_⟩
  have right := play.wellFormed.2
  have left : WellFormed R {u, d, w} := Finset.insert_subset hu right
  refine covers_opt conn left right (by simp) (by simp) ?_
  have split : R \ {d} = K ∪ off R d K := (part_split part).2.1
  rw [← om.alpha_sdiff, split, alpha_apart sep]
  exact covers_grouped ih root count sep keep.1 (covers_swap (covers_pair ck pair))
    (.refl left) (.refl right) (by rw [← board])
    (by rw [← board, Finset.inter_eq_left.mpr left]; grind)
    (by rw [← board, Finset.inter_eq_left.mpr right])
    (by rw [← board]; simp) (by rw [← board]; simp)

theorem marked_exit_cycle (h : TwoSides G S x y {y} B c)
    (hu : u ∈ B \ {c}) (uc : G.Adj u c)
    (count : alpha G B = 1 + alpha G (B \ {c}))
    (conn : Connected G (B \ {c}))
    (low : 2 * f G (B \ {c}) {u} < alpha G (B \ {c}))
    (cycle : TwoAt G (B \ {c}) u) : False := by
  have board := (marked_base h).1
  have sub : B \ {c} ⊆ S := by grind
  have ih : Below G (B \ {c}) := fun T ht ct size lt =>
    h.ctx.bad.below T (ht.trans sub) ct size (lt.trans_le (Finset.card_le_card sub))
  obtain ⟨_, play, free, cover⟩ := cycle_exit_cover hu conn ih low cycle
  exact marked_exit_frame h hu uc count play free cover

end FoolsSolitaire
