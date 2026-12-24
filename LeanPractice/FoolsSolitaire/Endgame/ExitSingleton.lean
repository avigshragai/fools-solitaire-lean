module

public import LeanPractice.FoolsSolitaire.Endgame.ExitFrame

/-! # Exiting with a singleton beside the unique large component -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B R : Finset V} {x y c u : V}

private theorem singleton_opening (ih : Below G S) (sub : R ⊆ S)
    (conn : Connected G R) (om : Omissible G R u)
    (one : (largeParts G (R \ {u})).card = 1)
    (single : ∃ r, {r} ∈ parts G (R \ {u})) :
    ∃ J, Reach G R {u} J ∧ u ∉ J ∧ Covers G R (insert u J) J := by
  have hu := om.1
  have restore : insert u (R \ {u}) = R := by grind
  have root : RootedAt G u (R \ {u}) := ⟨by simp, by rwa [restore]⟩
  obtain ⟨C, L, p, q, big, up, edge, diff, split, sep, _, ind⟩ := large_one root one
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  obtain ⟨cc, cs, _⟩ := mem_parts_iff.mp part
  obtain ⟨r, sr⟩ := single
  obtain ⟨v, hv, uv⟩ := (rooted_iff.mp root).2 _ sr
  have ur : G.Adj u r := (Finset.mem_singleton.mp hv) ▸ uv
  have hr := (mem_parts_iff.mp sr).2.1 (Finset.mem_singleton_self r)
  have ne : C ≠ {r} := by rintro rfl; simp at size
  have out := Finset.disjoint_right.mp (parts_separated G _ C part _ sr ne).1
    (Finset.mem_singleton_self r)
  have rl : r ∈ L := by rw [diff]; exact Finset.mem_sdiff.mpr ⟨hr, out⟩
  have hp := edge.1
  have hq := edge.2.1
  have pr := cs hp
  have qr := cs hq
  have pair := (below_piece ih cc (cs.trans (Finset.sdiff_subset.trans sub))
    (sub hu) (by grind) size).1
  have main : Covers G C {p, q} {q} :=
    covers_swap (covers_opt cc (Finset.singleton_subset_iff.mpr hq)
      (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
      (by simp) (by simp) (letters_edge cc pair edge).2.2)
  have leaves : Covers G L ∅ {r} := by
    apply covers_fixed (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr rl)
    · simpa [pegs] using ind
    · exact ⟨Finset.sdiff_subset, fun a ha b hb =>
        ind.2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1⟩
    · have bound : alpha G L ≤ L.card := alpha_le fun _ h => Finset.card_le_card h.1
      have pos := Finset.card_pos.mpr (show L.Nonempty from ⟨r, rl⟩)
      rw [pegs, Finset.sdiff_empty, pegs, Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_of_mem rl]
      omega
  have both := covers_apart main leaves sep
  rw [← split] at both
  have play : Step G R {u} {q, p} :=
    opening_step edge.2.2.symm up.symm (by grind) (by grind) (by grind)
      (by grind) (by grind) (by simp) (by unfold jump; grind)
  have first : Reach G R {u, q, p} {u, q, p} := .refl (by unfold WellFormed; grind)
  have pq := edge.2.2.ne
  have second : Step G R {q, p} {r, u, q} :=
    opening_step ur.symm up (by grind) hu play.reach.wellFormed.2
      (by grind) (by grind) (by simp) (by unfold jump; grind)
  refine ⟨{q, p}, play.reach, by grind, covers_opt conn first.wellFormed.1
    play.reach.wellFormed.2 (by simp) (by simp) ?_⟩
  rw [← om.alpha_sdiff]
  exact covers_after first second.reach Finset.sdiff_subset
    (by grind) (by grind) (by grind) (by grind) both

theorem marked_exit_singleton (h : TwoSides G S x y {y} B c)
    (hu : u ∈ B \ {c}) (uc : G.Adj u c)
    (count : alpha G B = 1 + alpha G (B \ {c}))
    (conn : Connected G (B \ {c})) (om : Omissible G (B \ {c}) u)
    (one : (largeParts G ((B \ {c}) \ {u})).card = 1)
    (single : ∃ r, {r} ∈ parts G ((B \ {c}) \ {u})) : False := by
  have board := (marked_base h).1
  obtain ⟨_, play, free, cover⟩ :=
    singleton_opening h.ctx.bad.below (by grind) conn om one single
  exact marked_exit_frame h hu uc count play free cover

end FoolsSolitaire
