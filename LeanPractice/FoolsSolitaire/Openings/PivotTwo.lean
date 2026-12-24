module

public import LeanPractice.FoolsSolitaire.Openings.RootGroups

/-! # Two large branches beyond the pivot -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S M H J B C L : Finset V} {a p b c d e : V}

private theorem pivot_moves (ha : a ∈ S) (ms : M ⊆ S \ {a})
    (hp : p ∈ M) (ap : G.Adj a p) (sub : H ⊆ M) (out : p ∉ H)
    (hb : b ∈ off S a M) (ab : G.Adj a b) (ad : G.Adj a d)
    (de : Edge G (off S a M) d e) (db : d ≠ b) (eb : e ≠ b) :
    Reach G S (insert p H) (insert p (insert e (insert b (insert a H)))) := by
  obtain ⟨hd, he, adj⟩ := de
  unfold off at hb hd he
  have first : Legal G S (insert p H) b a p := by
    refine ⟨?_, ?_, ha, ?_, ab.ne.symm, ?_, ap.ne, ab.symm, ap, ?_, ?_, by simp⟩
    · unfold WellFormed; grind
    all_goals grind
  have play := first.step.reach
  rw [jump, Finset.erase_insert out] at play
  refine play.trans (twoBranchOpening play.wellFormed.2 (by simp)
    ⟨ha, ?_, ad⟩ ⟨?_, ?_, adj⟩ ⟨ha, ?_, ap⟩ ?_ ?_ ?_ ?_ ?_)
  all_goals grind

theorem pivot_two_order (conn : Connected G S) (_ih : Below G S) (ha : a ∈ S)
    (hm : M ∈ parts G (S \ {a})) (hp : p ∈ M) (ap : G.Adj a p)
    (sub : H ⊆ M) (out : p ∉ H)
    (hB : B ∈ largeParts G (off S a M)) (hC : C ∈ largeParts G (off S a M))
    (ab : G.Adj a b) (bc : Edge G B b c) (ad : G.Adj a d) (de : Edge G C d e)
    (split : off S a M = B ∪ C ∪ L) (sep : Apart G B C)
    (bl : Apart G B L) (cl : Apart G C L) (ind : Independent G L L) :
    f G M (insert p H) + f G B {b} + f G C {e} + L.card ≤ f G S (insert p H) := by
  obtain ⟨board, apart, left, root⟩ := rooted_split conn ha hm
  obtain ⟨cb, bs⟩ := mem_parts_iff.mp (mem_largeParts.mp hB).1
  obtain ⟨cc, cs⟩ := mem_parts_iff.mp (mem_largeParts.mp hC).1
  have nb := Finset.disjoint_left.mp sep.1 bc.1
  have play := pivot_moves ha (mem_parts_iff.mp hm).2.1 hp ap sub out (bs.1 bc.1) ab ad
    ⟨cs.1 de.1, cs.1 de.2.1, de.2.2⟩ (ne_of_mem_of_not_mem de.1 nb)
    (ne_of_mem_of_not_mem de.2.1 nb)
  have branches := earn_apart
    (earn_opt cb (Finset.singleton_subset_iff.mpr bc.1) (.inl (Finset.singleton_nonempty b)))
    (earn_opt cc (Finset.singleton_subset_iff.mpr de.2.1) (.inl (Finset.singleton_nonempty e))) sep
  have leaves : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have rest := earn_apart branches leaves (apart_union_left.mpr ⟨bl, cl⟩)
  rw [← split] at rest
  have main := earn_opt (mem_parts_iff.mp hm).1 (Finset.insert_subset hp sub)
    (.inl (Finset.insert_nonempty p H))
  have all := earn_apart main rest apart
  have score := earn_after play (A := M ∪ off S a M)
    (J := insert p H ∪ (({b} ∪ {e}) ∪ ∅)) (by grind) (by
    have := left.1
    have := root.1
    have := bs.1 bc.1
    have := cs.1 de.2.1
    grind) (by grind) all
  omega

theorem pivot_two (conn : Connected G S) (ih : Below G S) (ha : a ∈ S)
    (hm : M ∈ parts G (S \ {a})) (hp : p ∈ M) (ap : G.Adj a p)
    (subH : H ⊆ M) (outH : p ∉ H) (subJ : J ⊆ M) (outJ : p ∉ J)
    (two : (largeParts G (off S a M)).card = 2) :
    f G M (insert p H) + f G M (insert p J) + alpha G (off S a M) +
      (off S a M \ carrier (largeParts G (off S a M))).card ≤
      f G S (insert p H) + f G S (insert p J) := by
  have root := (rooted_split conn ha hm).2.2.2
  obtain ⟨B, C, L, b, c, d, e, hB, hC, ne, ab, bc, ad, de, diff, split, sep, bl, cl, _, ind⟩ :=
    large_two root two
  have first := pivot_two_order conn ih ha hm hp ap subH outH hB hC ab bc ad de split sep bl cl ind
  have second := pivot_two_order conn ih ha hm hp ap subJ outJ hC hB ad de ab bc
    (by rw [split, Finset.union_comm B C]) (apart_symm sep) cl bl ind
  have pair {A : Finset V} (big : A ∈ largeParts G (off S a M)) :
      Connected G A ∧ PairBound G A := by
    obtain ⟨part, size⟩ := mem_largeParts.mp big
    obtain ⟨ca, inside⟩ := mem_parts_iff.mp part
    exact ⟨ca, (below_piece ih ca (inside.1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      ha (fun h => root.1 (inside.1 h)) size).1⟩
  have ub := (letters_edge (pair hB).1 (pair hB).2 bc).1
  have vc := (letters_edge (pair hC).1 (pair hC).2 de).1
  have both : ({B, C} : Finset (Finset V)) = largeParts G (off S a M) :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hB (Finset.singleton_subset_iff.mpr hC))
      (by simp [two, ne])
  have cover : carrier (largeParts G (off S a M)) = B ∪ C := by
    rw [← both]
    ext
    simp [carrier]
  have al : alpha G L = L.card :=
    le_antisymm (alpha_le fun _ hi => Finset.card_le_card hi.1) ind.card_le_alpha
  rw [cover, ← diff, split, alpha_apart (apart_union_left.mpr ⟨bl, cl⟩), alpha_apart sep, al]
  omega

end FoolsSolitaire
