module

public import LeanPractice.FoolsSolitaire.Openings.RootGroups

/-! # Prescribed starts with two contacts and one large remaining part -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A H : Finset V} {d w t : V}

private theorem extra_moves {u v : V} (play : Reach G S H {d, w})
    (ht : t ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (dw : G.Adj d w) (dt : G.Adj d t) (du : G.Adj d u) (uv : G.Adj u v)
    (wt : w ≠ t) (vd : v ≠ d) (wu : w ≠ u) (wv : w ≠ v) (tu : t ≠ u) (tv : t ≠ v) :
    Reach G S H {d, t, v, u} ∧ Reach G S H {d, t, w, v} := by
  have valid := play.wellFormed.2
  have hd : d ∈ S := valid (by simp)
  have hw : w ∈ S := valid (by simp)
  have vud : Legal G S {d, w} v u d :=
    ⟨valid, hv, hu, hd, uv.ne.symm, vd, du.ne.symm, uv.symm, du.symm,
      by simp [vd, wv.symm], by simp [du.ne.symm, wu.symm], by simp⟩
  have first : Reach G S H {v, u, w} :=
    play.tail ⟨v, u, d, vud, by have := dw.ne; unfold jump; grind⟩
  have free : d ∉ ({v, u, w} : Finset V) := by simp [vd.symm, du.ne, dw.ne]
  have filled : t ∉ ({v, u, w} : Finset V) := by simp [tv, tu, wt.symm]
  have tdw : Legal G S {v, u, w} t d w :=
    ⟨first.wellFormed.2, ht, hd, hw, dt.ne.symm, wt.symm, dw.ne, dt.symm, dw,
      filled, free, by simp⟩
  have tdu : Legal G S {v, u, w} t d u :=
    ⟨first.wellFormed.2, ht, hd, hu, dt.ne.symm, tu, du.ne, dt.symm, du,
      filled, free, by simp⟩
  have := uv.ne
  exact ⟨first.tail ⟨t, d, w, tdw, by unfold jump; grind⟩,
    first.tail ⟨t, d, u, tdu, by unfold jump; grind⟩⟩

private theorem extra_score {B L J K : Finset V}
    (split : S \ {d} = A ∪ (B ∪ L)) (sep : Apart G A (B ∪ L))
    (bl : Apart G B L) (ind : Independent G L L)
    (ca : Connected G A) (cb : Connected G B)
    (ja : J ⊆ A) (kb : K ⊆ B) (jn : J.Nonempty) (kn : K.Nonempty)
    (play : Reach G S H (insert d (J ∪ K))) :
    2 * f G A J + (2 * f G B K + 2 * L.card) ≤ 2 * f G S H := by
  have fixed : Earn G L ∅ (2 * L.card) :=
    ⟨∅, .refl (by simp [WellFormed]), by simpa [pegs] using ind, by simp [pegs]⟩
  have earn := earn_apart (earn_opt ca ja (.inl jn))
    (earn_apart (earn_opt cb kb (.inl kn)) fixed bl) sep
  rw [Finset.union_empty, ← split] at earn
  exact earn_after play Finset.sdiff_subset (by grind) (by grind) earn

theorem prescribed_one_extra (conn : Connected G S) (ih : Below G S) (om : Omissible G S d)
    (ha : A ∈ parts G (S \ {d})) (hw : w ∈ A) (ht : t ∈ A) (ne : w ≠ t)
    (dw : G.Adj d w) (dt : G.Adj d t) (one : (largeParts G (off S d A)).card = 1)
    (play : Reach G S H {d, w}) : alpha G S ≤ 2 * f G S H := by
  obtain ⟨_, sep, ra, root⟩ := rooted_split conn om.1 ha
  obtain ⟨B, L, u, v, hb, du, ⟨hu, hv, uv⟩, _, split, bl, _, ind⟩ := large_one root one
  obtain ⟨part, size⟩ := mem_largeParts.mp hb
  obtain ⟨ca, subA, _⟩ := mem_parts_iff.mp ha
  obtain ⟨cb, subB, _⟩ := mem_parts_iff.mp part
  have asub : A ⊆ S := subA.trans Finset.sdiff_subset
  have bsub : B ⊆ S := subB.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have out : d ∉ B := fun h => root.1 (subB h)
  have diff : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rintro a h b h' rfl
    exact Finset.disjoint_left.mp sep.1 h (subB h')
  obtain ⟨left, right⟩ := extra_moves play (asub ht) (bsub hu) (bsub hv) dw dt du uv ne
    (fun e => out (e ▸ hv)) (diff w hw u hu) (diff w hw v hv)
    (diff t ht u hu) (diff t ht v hv)
  have board : S \ {d} = A ∪ (B ∪ L) := (part_split ha).2.1.trans
    (congrArg (fun D => A ∪ D) split)
  rw [split] at sep
  have first := extra_score (H := H) (J := {t}) (K := {v, u}) board sep bl ind ca cb
    (by grind) (by grind) (by simp) (by simp)
    (by convert left using 1; grind)
  have second := extra_score (H := H) (J := {t, w}) (K := {v}) board sep bl ind ca cb
    (by grind) (by grind) (by simp) (by simp)
    (by convert right using 1; grind)
  have pa := ((below_piece ih ca asub om.1 ra.1
    (Finset.one_lt_card.mpr ⟨w, hw, t, ht, ne⟩)).1 t ht w hw ne.symm).2.2.2
  have pb := ((below_piece ih cb bsub om.1 out size).1 v hv u hu uv.ne.symm).2.2.2
  have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  rw [← om.alpha_sdiff, board, alpha_apart sep, alpha_apart bl]
  omega

end FoolsSolitaire
