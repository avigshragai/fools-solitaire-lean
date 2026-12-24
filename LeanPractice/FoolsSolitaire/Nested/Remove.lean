module

public import LeanPractice.FoolsSolitaire.Nested.Setup
public import LeanPractice.FoolsSolitaire.Openings.Pivot
public import LeanPractice.FoolsSolitaire.Openings.PivotTwo

/-! # Removing an omissible contact in the nested bound -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S M H : Finset V} {p q y a b : V}

private theorem remove_inside (ha : a ∈ S) (eq : S \ {a} = M) (conn : Connected G M)
    (hp : p ∈ M) (hb : b ∈ M) (bp : b ≠ p) (ab : G.Adj a b) (pa : G.Adj p a)
    (sub : H ⊆ M) (out : p ∉ H) (bout : b ∉ H) :
    f G M (insert b H) ≤ f G S (insert p H) := by
  have legal : Legal G S (insert p H) b a p := by
    refine ⟨?_, ?_, ha, ?_, ab.ne.symm, bp, pa.ne.symm, ab.symm, pa.symm, ?_, ?_, by simp⟩
    · unfold WellFormed
      grind
    all_goals grind
  have play := legal.step.reach
  rw [jump, Finset.erase_insert out] at play
  have score := earn_after play (A := M) (by grind) (by grind) (by grind)
    (earn_opt conn (Finset.insert_subset hb sub) (.inl (Finset.insert_nonempty b H)))
  omega

theorem nested_remove (h : BadQ G S p q y) (omitA : Omissible G S a)
    (_ap : a ≠ p) (_aq : a ≠ q) (_ay : a ≠ y) (pa : G.Adj p a)
    (hm : M ∈ parts G (S \ {a})) (hp : p ∈ M) (hq : q ∈ M) (hy : y ∈ M)
    (hb : b ∈ S) (bp : b ≠ p) (bq : b ≠ q) (by' : b ≠ y) (ab : G.Adj a b) :
    False := by
  obtain ⟨sub, split, sep⟩ := part_split hm
  have conn := (mem_parts_iff.mp hm).1
  have outside : a ∉ M := fun ha => by simpa using sub ha
  have small := below_piece h.below conn (sub.trans Finset.sdiff_subset) omitA.1 outside
    (Finset.one_lt_card.mpr ⟨q, hq, y, hy, h.hty⟩)
  have one : ({q} : Finset V) ⊆ M := Finset.singleton_subset_iff.mpr hq
  have both : ({q, y} : Finset V) ⊆ M :=
    Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hy)
  have out₁ : p ∉ ({q} : Finset V) := by simp [h.hst]
  have out₂ : p ∉ ({q, y} : Finset V) := by simp [h.hst, h.hsy]
  have score : alpha G S ≤ f G S {p, q} + f G S {p, q, y} + 1 := by
    by_cases ne : (off S a M).Nonempty
    · have total : alpha G S = alpha G M + alpha G (off S a M) := by
        rw [← omitA.alpha_sdiff, split, alpha_apart sep]
        rfl
      have pair := (small.1 q hq y hy h.hty).2.2.2
      by_cases zero : (largeParts G (off S a M)).card = 0
      · have count := (large_zero zero).2.1
        have pos := Finset.card_pos.mpr ne
        have first := pivot_fixed h.conn h.below omitA.1 hm hp pa.symm one out₁
          (.inl (Finset.singleton_nonempty _)) zero ne
        have second := pivot_fixed h.conn h.below omitA.1 hm hp pa.symm both out₂
          (.inl (Finset.insert_nonempty _ _)) zero ne
        omega
      by_cases two : (largeParts G (off S a M)).card = 2
      · have games := pivot_two h.conn h.below omitA.1 hm hp pa.symm one out₁ both out₂ two
        obtain ⟨_, _, _, _, _, _, nested⟩ :=
          small.2.2.1 p hp q hq y hy h.hst h.hsy h.hty
        omega
      have pos := Nat.one_le_iff_ne_zero.mpr zero
      have first := pivot_grouped h.conn h.below omitA.1 hm hp pa.symm one out₁
        (.inl (Finset.singleton_nonempty _)) pos two
      have second := pivot_grouped h.conn h.below omitA.1 hm hp pa.symm both out₂
        (.inl (Finset.insert_nonempty _ _)) pos two
      omega
    · have eq : S \ {a} = M := by
        change S \ {a} = M ∪ off S a M at split
        simpa [Finset.not_nonempty_iff_eq_empty.mp ne] using split
      have bm : b ∈ M := by rw [← eq]; simp [hb, ab.ne.symm]
      have first := remove_inside omitA.1 eq conn hp bm bp ab pa one out₁ (by simp [bq])
      have second := remove_inside omitA.1 eq conn hp bm bp ab pa both out₂ (by simp [bq, by'])
      obtain ⟨_, _, _, _, _, _, nested⟩ := small.2.2.1 b bm q hq y hy bq by' h.hty
      rw [← omitA.alpha_sdiff, eq]
      omega
  exact h.fail ⟨h.hs, h.ht, h.hy, h.hst, h.hsy, h.hty, score⟩

end FoolsSolitaire
