module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Completing returns from a branch -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B A D J K : Finset V} {c x : V} {m n k : ℕ}

def BranchCase (G : SimpleGraph V) (B : Finset V) (c x : V) : Prop :=
  (∃ k, Return G B x c k ∧ 2 * k ≥ alpha G B) ∨
  (∃ t ∈ B, G.Adj c t ∧ f G B {c} + f G B {t} ≥ alpha G B + 1) ∨
  (Connected G (B \ {c}) ∧
    ∃ i ∈ B \ {c}, ∃ r ∈ B \ {c}, ∃ q ∈ B \ {c},
      i ≠ r ∧ i ≠ q ∧ r ≠ q ∧ G.Adj c i ∧ G.Adj c r ∧ G.Adj r q ∧
      2 * f G (B \ {c}) {r} > alpha G B)

theorem branch_case_iff (B : Finset V) :
    BranchBound G B ↔ ∀ c, Omissible G B c → ∀ x ∉ B, G.Adj x c → BranchCase G B c x :=
  Iff.rfl

theorem return_after (hx : x ∉ B) (hc : c ∈ B) (play : Reach G (insert x B) {x} K)
    (vx : x ∈ K) (vc : c ∈ K) (a : Earn G (B \ {c}) (K ∩ (B \ {c})) n) :
    ∃ k, Return G B x c k ∧ n ≤ 2 * k := by
  obtain ⟨L, rest, ind, count⟩ := a
  have sub : B \ {c} ⊆ insert x B := by grind
  have full := play.trans (rest.lift sub play.wellFormed.2)
  have eq : pegs B ((K \ (B \ {c})) ∪ L) = pegs (B \ {c}) L := by
    unfold pegs
    grind
  refine ⟨_, ⟨hx, hc, _, full, by grind, by grind, ?_, le_rfl⟩, ?_⟩
  · rw [eq]
    exact ⟨ind.1.trans Finset.sdiff_subset, ind.2⟩
  · rw [eq]
    exact count

theorem return_group (hx : x ∉ B) (hc : c ∈ B) (split : B \ {c} = A ∪ D)
    (sep : Apart G A D) (batch : Batch G c D n) (a : Earn G A J m)
    (play : Reach G (insert x B) {x} ({x, c} ∪ J)) :
    ∃ k, Return G B x c k ∧ m + n ≤ 2 * k := by
  obtain ⟨_, L, moves, hole, ind, count⟩ := batch
  have ja : J ⊆ A := a.choose_spec.1.wellFormed.1
  have ld : L ⊆ insert c D := moves.wellFormed.2
  have dis := Finset.disjoint_left.mp sep.1
  have dsub : D ⊆ B \ {c} := by rw [split]; exact Finset.subset_union_right
  have sub : insert c D ⊆ insert x B := by grind
  have start : ({x, c} ∪ J) ∩ insert c D = {c} := by grind
  rw [← start] at moves
  have combined := play.trans (moves.lift sub play.wellFormed.2)
  -- The batch restores c. Freeze its remaining pegs while playing on A.
  have fixed : Earn G D (L ∩ D) n := by
    refine ⟨_, .refl Finset.inter_subset_right, ?_⟩
    have eq : pegs D (L ∩ D) = pegs D L := by unfold pegs; grind
    rw [eq]
    exact ⟨ind, count⟩
  apply return_after hx hc combined (by grind) (by grind)
  have endpoint : ((({x, c} ∪ J) \ insert c D) ∪ L) ∩ (B \ {c}) = J ∪ (L ∩ D) := by
    grind
  rw [endpoint, split]
  exact earn_apart a fixed sep

theorem return_keep (ret : Return G B x c k) : Batch G x B (2 * k) := by
  obtain ⟨hx, _, K, play, vx, _, ind, count⟩ := ret
  exact ⟨hx, K, play, vx, ind, Nat.mul_le_mul_left 2 count⟩

end FoolsSolitaire
