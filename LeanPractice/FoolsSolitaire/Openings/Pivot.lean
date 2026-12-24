module

public import LeanPractice.FoolsSolitaire.Openings.RootGroups

/-! # Opening through a pivot into a distinguished component -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S M H : Finset V} {a p b : V}

private theorem pivot_play (ha : a ∈ S) (hm : M ∈ parts G (S \ {a}))
    (hp : p ∈ M) (ap : G.Adj a p) (sub : H ⊆ M) (out : p ∉ H)
    (hb : b ∈ off S a M) (ab : G.Adj a b) :
    Reach G S (insert p H) (insert a (H ∪ {b})) := by
  have ms := (mem_parts_iff.mp hm).2.1
  unfold off at hb
  have legal : Legal G S (insert p H) b a p := by
    refine ⟨?_, ?_, ha, ?_, ab.ne.symm, ?_, ap.ne, ab.symm, ap, ?_, ?_, by simp⟩
    · unfold WellFormed; grind
    all_goals grind
  have play := legal.step.reach
  rwa [show jump (insert p H) b a p = insert a (H ∪ {b}) by
    unfold jump
    rw [Finset.erase_insert out]
    grind] at play

theorem pivot_fixed (conn : Connected G S) (_ih : Below G S) (ha : a ∈ S)
    (hm : M ∈ parts G (S \ {a})) (hp : p ∈ M) (ap : G.Adj a p)
    (sub : H ⊆ M) (out : p ∉ H) (start : H.Nonempty ∨ M.card = 1)
    (zero : (largeParts G (off S a M)).card = 0) (ne : (off S a M).Nonempty) :
    f G M H + (off S a M).card ≤ f G S (insert p H) + 1 := by
  obtain ⟨board, sep, left, root⟩ := rooted_split conn ha hm
  obtain ⟨ind, _, touch⟩ := large_zero zero
  obtain ⟨b, hb⟩ := ne
  have play := pivot_play ha hm hp ap sub out hb (touch a root b hb)
  have fixed := earn_fixed (G := G) (Finset.singleton_subset_iff.mpr hb)
    ⟨Finset.sdiff_subset, fun _ hx _ hy => ind.2 _ (Finset.mem_sdiff.mp hx).1 _
      (Finset.mem_sdiff.mp hy).1⟩
  have both := earn_apart (earn_opt (mem_parts_iff.mp hm).1 sub start) fixed sep
  have score := earn_after play (A := M ∪ off S a M)
    (by grind) (by
      have := left.1
      have := root.1
      grind) (by grind) both
  rw [pegs, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hb),
    Finset.card_singleton] at score
  omega

theorem pivot_grouped (conn : Connected G S) (ih : Below G S) (ha : a ∈ S)
    (hm : M ∈ parts G (S \ {a})) (hp : p ∈ M) (ap : G.Adj a p)
    (sub : H ⊆ M) (out : p ∉ H) (start : H.Nonempty ∨ M.card = 1)
    (pos : 1 ≤ (largeParts G (off S a M)).card)
    (count : (largeParts G (off S a M)).card ≠ 2) :
    2 * f G M H + alpha G (off S a M) ≤ 2 * f G S (insert p H) + 1 := by
  obtain ⟨board, sep, left, root⟩ := rooted_split conn ha hm
  obtain ⟨B, big⟩ := Finset.card_pos.mp pos
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  obtain ⟨b, hb, ab⟩ := (rooted_iff.mp root).2 B part
  have inside := (mem_parts_iff.mp part).2.1
  have play := pivot_play ha hm hp ap sub out (inside hb) ab
  have cb := (mem_parts_iff.mp part).1
  have bs : B ⊆ S := inside.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have abOut : a ∉ B := fun h => root.1 (inside h)
  have bound := ((below_piece ih cb bs ha abOut size).2.1.1 b hb).2
  obtain ⟨split, restSep, restRoot, erase⟩ := large_peel root big
  have remaining : (largeParts G (off S a M \ B)).card ≠ 1 := by
    rw [erase, Finset.card_erase_of_mem big]
    omega
  have both := earn_apart (earn_opt (mem_parts_iff.mp hm).1 sub start)
    (earn_opt cb (Finset.singleton_subset_iff.mpr hb) (.inl (Finset.singleton_nonempty b)))
    (apart_subset_right sep inside)
  have apart := apart_union_left.mpr
    ⟨apart_subset_right sep Finset.sdiff_subset, restSep⟩
  have whole : insert a (M ∪ B ∪ (off S a M \ B)) = S := by
    rw [Finset.union_assoc, ← split, ← board]
  have score := rooted_batch_finish ih restRoot remaining apart
    (by simp [left.1, abOut]) both play (Finset.subset_of_eq whole)
    (by rw [whole]; exact Finset.inter_eq_left.mpr play.wellFormed.2)
    (by rw [whole]; simp)
  rw [split, alpha_apart restSep]
  omega

end FoolsSolitaire
