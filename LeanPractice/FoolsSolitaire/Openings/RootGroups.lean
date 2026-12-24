module

public import LeanPractice.FoolsSolitaire.Graph.LargeParts
public import LeanPractice.FoolsSolitaire.Core.Earn
public import LeanPractice.FoolsSolitaire.Openings.Schedules

/-! # Rooted batches with singleton components -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A D H J K : Finset V} {p z : V} {m : ℕ}

theorem below_piece (ih : Below G S) (conn : Connected G A) (sub : A ⊆ S)
    (hz : z ∈ S) (out : z ∉ A) (size : 2 ≤ A.card) : Bundle G A :=
  ih A sub conn size (Finset.card_lt_card ⟨sub, fun back => out (back hz)⟩)

omit [DecidableEq V] in
private theorem small_parts (small : ¬ 2 ≤ A.card) : largeParts G A = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro B hb
  obtain ⟨part, size⟩ := mem_largeParts.mp hb
  exact small (size.trans (Finset.card_le_card (mem_parts_iff.mp part).2.1))

theorem rooted_batch (ih : Below G S) (hp : p ∈ S) (sub : D ⊆ S)
    (root : RootedAt G p D) (count : (largeParts G D).card ≠ 1) :
    Batch G p D (alpha G D) := by
  induction D using Finset.strongInductionOn with
  | _ D rec =>
    by_cases big : ∀ A ∈ parts G D, 2 ≤ A.card
    · have allParts : largeParts G D = parts G D := Finset.filter_true_of_mem big
      rw [allParts] at count
      have bound : ∀ A ∈ parts G D, PairBound G A := by
        intro A ha
        have inside := (mem_parts_iff.mp ha).2.1
        exact (below_piece ih (mem_parts_iff.mp ha).1 (inside.trans sub) hp
          (fun h => root.1 (inside h)) (big A ha)).1
      have batch := groupable_batch (parts_separated G D)
        (show p ∉ carrier (parts G D) by rw [carrier_parts]; exact root.1)
        (fun _ ha => (mem_parts_iff.mp ha).1) big (rooted_iff.mp root).2 bound count
      rwa [carrier_parts, ← alpha_parts] at batch
    push Not at big
    obtain ⟨A, ha, small⟩ := big
    obtain ⟨inside, split, sep⟩ := part_split ha
    obtain ⟨left, right⟩ := rooted_peel root sep split
    have empty : largeParts G A = ∅ := small_parts (by omega)
    have same : largeParts G D = largeParts G (D \ A) := by
      have eq := congrArg (parts G) split
      rw [parts_apart sep] at eq
      unfold largeParts at empty ⊢
      rw [eq, Finset.filter_union, empty, Finset.empty_union]
    have strict : D \ A ⊂ D := by
      obtain ⟨x, hx⟩ := (mem_parts_iff.mp ha).1.1
      exact ⟨Finset.sdiff_subset, fun back => (Finset.mem_sdiff.mp (back (inside hx))).2 hx⟩
    rw [same] at count
    have rest := rec _ strict (Finset.sdiff_subset.trans sub) right count
    have fixed : Batch G p A (alpha G A) := by
      obtain ⟨ind, score, _⟩ := large_zero (Finset.card_eq_zero.mpr empty)
      refine ⟨left.1, {p}, .refl (by simp [WellFormed]), by simp, ?_⟩
      have full : pegs A {p} = A := by unfold pegs; have := left.1; grind
      rw [full, score]
      exact ⟨ind, by omega⟩
    rw [split, alpha_apart sep]
    exact batch_combine fixed rest sep.1 sep.2

theorem rooted_batch_finish (ih : Below G S) (root : RootedAt G p D)
    (count : (largeParts G D).card ≠ 1) (sep : Apart G A D) (out : p ∉ A)
    (earn : Earn G A J m) (play : Reach G S H K) (sub : insert p (A ∪ D) ⊆ S)
    (start : K ∩ insert p (A ∪ D) = insert p J) (vacant : S \ insert p (A ∪ D) ⊆ K) :
    m + alpha G D ≤ 2 * f G S H := by
  have hp := sub (Finset.mem_insert_self _ _)
  have ds : D ⊆ S := fun _ hx => sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  exact earn_after play sub start vacant
    (earn_batch (rooted_batch ih hp ds root count) earn sep out)

end FoolsSolitaire
