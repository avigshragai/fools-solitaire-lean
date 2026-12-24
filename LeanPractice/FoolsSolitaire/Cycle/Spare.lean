module

public import LeanPractice.FoolsSolitaire.Cycle.Arms

/-! # A spare contact on the chosen arm, §5.3 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L H I : Finset V} {x y a b d w t c q : V}

private theorem spare_finish {J K : Finset V}
    (board : S = insert d (A ∪ (B ∪ L))) (da : d ∉ A) (db : d ∉ B ∪ L)
    (sep : Apart G A (B ∪ L)) (bl : Apart G B L) (ind : Independent G L L)
    (ca : Connected G A) (cb : Connected G B)
    (ja : J ⊆ A) (kb : K ⊆ B) (nj : J.Nonempty) (nk : K.Nonempty)
    (play : Reach G S I (insert d (J ∪ K))) :
    f G A J + f G B K + L.card ≤ f G S I := by
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have right := earn_apart (earn_opt cb kb (.inl nk)) fixed bl
  rw [Finset.union_empty] at right
  have both := earn_apart (earn_opt ca ja (.inl nj)) right sep
  have score := earn_after play (by grind) (by grind) (by grind) both
  omega

-- H is either empty or {y}. Only the holes after bax constrain the source t.
private theorem spare_game
    (board : S = insert d (A ∪ (B ∪ L))) (da : d ∉ A) (db : d ∉ B ∪ L)
    (sep : Apart G A (B ∪ L)) (bl : Apart G B L) (ind : Independent G L L)
    (ca : Connected G A) (cb : Connected G B)
    (dc : G.Adj d c) (cq : Edge G B c q) (dw : G.Adj d w) (wa : w ∈ A)
    (ta : t ∈ A) (dt : G.Adj d t) (tw : t ≠ w)
    (sub : H ⊆ A) (free : t ∉ H) (wh : w ∉ H)
    (play : Reach G S I (insert d (insert w H))) :
    f G A (insert t H) + f G B {c,q} + L.card ≤ f G S I ∧
    f G A (insert w (insert t H)) + f G B {q} + L.card ≤ f G S I := by
  obtain ⟨hc, hq, adj⟩ := cq
  have dis := Finset.disjoint_left.mp sep.1
  have first : Step G S (insert d (insert w H)) (insert q (insert c (insert w H))) := by
    refine opening_step adj.symm dc.symm ?_ ?_ play.wellFormed.2 ?_ ?_ (by simp) ?_
    all_goals grind [jump]
  have mid := play.tail first
  have finish := fun {J K : Finset V} =>
    spare_finish board da db sep bl ind ca cb (I := I) (J := J) (K := K)
  constructor
  · refine finish (Finset.insert_subset ta sub)
      (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hq)) (by simp) (by simp)
      (mid.tail ?_)
    refine opening_step dt.symm dw ?_ ?_ mid.wellFormed.2 ?_ ?_ (by simp) ?_
    all_goals grind [jump]
  · refine finish (Finset.insert_subset wa (Finset.insert_subset ta sub))
      (Finset.singleton_subset_iff.mpr hq) (by simp) (by simp) (mid.tail ?_)
    refine opening_step dt.symm dc ?_ ?_ mid.wellFormed.2 ?_ ?_ (by simp) ?_
    all_goals grind [jump]

theorem direction_spare (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
    (ya : y ≠ a) (yb : y ≠ b) (yA : y ∈ A)
    (one : (largeParts G (off S d A)).card = 1)
    (tA : t ∈ A) (dt : G.Adj d t) (tw : t ≠ w) (ty : t ≠ y) : False := by
  obtain ⟨first, second⟩ := pick_open arm bad.hy bad.ne.symm ya yb
  have wy : w ≠ y := by rcases arm.choice with h | h <;> grind
  obtain ⟨board, sep, ra, rd⟩ := rooted_split bad.conn arm.hd arm.part
  obtain ⟨B, L, c, q, big, dc, cq, _, split, bl, _, ind⟩ := large_one rd one
  rw [split] at board sep rd
  have ca := (mem_parts_iff.mp arm.part).1
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  have cb := (mem_parts_iff.mp part).1
  have ia := below_piece bad.below ca (by grind) arm.hd ra.1
    (Finset.one_lt_card.mpr ⟨t, tA, w, arm.wA, tw⟩)
  have ib := below_piece bad.below cb (by grind) arm.hd
    (fun hd => rd.1 (Finset.mem_union_left _ hd)) size
  have left := spare_game board ra.1 rd.1 sep bl ind ca cb dc cq arm.dw arm.wA
    tA dt tw (Finset.empty_subset _) (by simp) (by simp) first
  rw [show insert t (∅ : Finset V) = {t} by simp] at left
  have right := spare_game board ra.1 rd.1 sep bl ind ca cb dc cq arm.dw arm.wA
    tA dt tw (Finset.singleton_subset_iff.mpr yA) (by simp [ty]) (by simp [wy]) second
  have bound : alpha G S ≤ alpha G A + (alpha G B + L.card) := by
    have del : S \ {d} = A ∪ (B ∪ L) := by
      have := ra.1
      have := rd.1
      grind
    rw [← arm.omissible.alpha_sdiff, del, alpha_apart sep, alpha_apart bl]
    exact Nat.add_le_add_left (Nat.add_le_add_left
      (alpha_le fun _ hi => Finset.card_le_card hi.1) _) _
  apply bad.fail
  refine ⟨bad.hx, bad.hy, bad.ne, ?_⟩
  by_cases high : alpha G B ≤ 2 * f G B {c,q}
  · have pair := (pairBound_apply ia.1 tA yA ty).2.2.2
    omega
  · have surplus := low_surplus (by rw [Nat.add_comm]; exact (letters_edge cb ib.1 cq).2.2 :
        alpha G B ≤ f G B {c,q} + f G B {q}) (Nat.lt_of_not_ge high)
    obtain ⟨_, _, _, _, _, _, nested⟩ := ia.2.2.1 w arm.wA t tA y yA tw.symm wy ty
    omega

end FoolsSolitaire
