module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Single-hole play on the four-cycle -/

@[expose] public section

namespace FoolsSolitaire

def fourCycle : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j => i.val % 2 ≠ j.val % 2

def fourBoard : Finset (Fin 4) := {0, 1, 2, 3}

theorem fourCycle_adj (i j : Fin 4) :
    fourCycle.Adj i j ↔ i.val % 2 ≠ j.val % 2 := by
  rw [fourCycle, SimpleGraph.fromRel_adj]
  grind

private theorem onBoard : ∀ i : Fin 4, i ∈ fourBoard := by decide

theorem fourCycle_connected : Connected fourCycle fourBoard := by
  refine ⟨⟨0, onBoard 0⟩, ?_⟩
  rintro A sub ⟨u, hu⟩ proper
  by_contra noCross
  have closed (a b : Fin 4) (ha : a ∈ A) (diff : a.val % 2 ≠ b.val % 2) : b ∈ A := by
    by_contra hb
    exact noCross ⟨a, ha, b, onBoard b, hb, (fourCycle_adj a b).mpr diff⟩
  apply proper
  apply Finset.Subset.antisymm sub
  intro v _
  by_cases diff : u.val % 2 ≠ v.val % 2
  · exact closed u v hu diff
  by_cases even : u.val % 2 = 0
  · exact closed 1 v (closed u 1 hu (by simp [even])) (by simp [← not_ne_iff.mp diff, even])
  · exact closed 0 v (closed u 0 hu (by simpa using even))
      (by simp [← not_ne_iff.mp diff, Ne.symm even])

-- Each parity class has two vertices and meets every edge.
private theorem parityClass {I : Finset (Fin 4)} (ind : Independent fourCycle fourBoard I) :
    ∃ C : Finset (Fin 4), I ⊆ C ∧ C.card = 2 ∧
      ∀ p q, fourCycle.Adj p q → p ∈ C ∨ q ∈ C := by
  by_cases even : ∀ i ∈ I, i.val % 2 = 0
  · refine ⟨{0, 2}, ?_, by decide, ?_⟩
    · intro i hi
      exact (by decide : ∀ j : Fin 4, j.val % 2 = 0 → j ∈ ({0, 2} : Finset (Fin 4))) i
        (even i hi)
    · simp only [fourCycle_adj]
      decide
  · push Not at even
    obtain ⟨i, hi, odd⟩ := even
    refine ⟨{1, 3}, ?_, by decide, ?_⟩
    · intro j hj
      have same := ind.2 i hi j hj
      rw [fourCycle_adj, not_ne_iff] at same
      exact (by decide : ∀ k : Fin 4, k.val % 2 ≠ 0 → k ∈ ({1, 3} : Finset (Fin 4))) j
        (same ▸ odd)
    · simp only [fourCycle_adj]
      decide

theorem fourCycle_alpha : alpha fourCycle fourBoard = 2 := by
  apply Nat.le_antisymm
  · apply alpha_le
    intro I ind
    obtain ⟨C, sub, size, _⟩ := parityClass ind
    exact (Finset.card_le_card sub).trans_eq size
  · have ind : Independent fourCycle fourBoard {0, 2} := by
      refine ⟨fun i _ => onBoard i, ?_⟩
      simp only [fourCycle_adj]
      decide
    exact (show 2 = ({0, 2} : Finset (Fin 4)).card by decide).trans_le ind.card_le_alpha

theorem fourCycle_one (i : Fin 4) : f fourCycle fourBoard {i} = 1 := by
  have valid : WellFormed fourBoard {i} := Finset.singleton_subset_iff.mpr (onBoard i)
  have start : (pegs fourBoard {i}).card = 3 := by
    rw [pegs, Finset.card_sdiff_of_subset valid, Finset.card_singleton]
    decide
  refine Nat.le_antisymm (f_le ?_) (f_positive fourCycle valid
    (Finset.card_pos.mp (by omega)))
  rintro K ⟨play, terminal⟩
  cases play with
  | refl =>
    have bound := (terminal.independent fourCycle_connected (by simp)).card_le_alpha
    rw [fourCycle_alpha, start] at bound
    omega
  | @tail H _ _ step =>
    obtain ⟨p, q, r, ⟨_, _, _, _, _, _, _, adj, _⟩, rfl⟩ := step
    have hp : p ∈ jump H p q r := Finset.mem_insert_self _ _
    have ind := terminal.independent fourCycle_connected ⟨p, hp⟩
    obtain ⟨C, sub, size, meets⟩ := parityClass ind
    have strict : pegs fourBoard (jump H p q r) ⊂ C := by
      refine ⟨sub, fun back => ?_⟩
      rcases meets p q adj with left | right
      · exact (Finset.mem_sdiff.mp (back left)).2 hp
      · exact (Finset.mem_sdiff.mp (back right)).2 (by simp [jump])
    have lt := Finset.card_lt_card strict
    omega

end FoolsSolitaire
