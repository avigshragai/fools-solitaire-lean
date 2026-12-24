module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range

/-!
# Fool's Solitaire on a finite active board

Positions record the holes. Plays and scores use a fixed ambient graph so
that restricting the board preserves vertex labels.
-/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*}

/-- Both the active board and its positions use the ambient vertex labels. -/
def WellFormed (S H : Finset V) : Prop := H ⊆ S

/-- An ambient edge with both ends on the active board. -/
def Edge (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ G.Adj u v

/-- A connected board is nonempty and every nontrivial cut has a crossing edge. -/
def Connected (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ A : Finset V, A ⊆ S → A.Nonempty → A ≠ S →
    ∃ u ∈ A, ∃ v ∈ S, v ∉ A ∧ G.Adj u v

def Independent (G : SimpleGraph V) (S I : Finset V) : Prop :=
  I ⊆ S ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- The endpoints may be adjacent. Only the two edges through q are required. -/
def Legal (G : SimpleGraph V) (S H : Finset V) (p q r : V) : Prop :=
  WellFormed S H ∧ p ∈ S ∧ q ∈ S ∧ r ∈ S ∧
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ G.Adj p q ∧ G.Adj q r ∧
  p ∉ H ∧ q ∉ H ∧ r ∈ H

def Terminal (G : SimpleGraph V) (S H : Finset V) : Prop :=
  WellFormed S H ∧ ∀ p q r, ¬ Legal G S H p q r

/-- Maximum qualifying count up to and including the bound.
The supremum of an empty finset of naturals is zero. -/
noncomputable def maxCount (bound : ℕ) (qualifies : ℕ → Prop) : ℕ := by
  classical
  exact ((Finset.range (bound + 1)).filter qualifies).sup id

noncomputable def alpha (G : SimpleGraph V) (S : Finset V) : ℕ :=
  maxCount S.card fun n => ∃ I, Independent G S I ∧ I.card = n

variable [DecidableEq V]

def pegs (S H : Finset V) : Finset V := S \ H

def jump (H : Finset V) (p q r : V) : Finset V :=
  insert p (insert q (H.erase r))

def Step (G : SimpleGraph V) (S H K : Finset V) : Prop :=
  ∃ p q r, Legal G S H p q r ∧ K = jump H p q r

/-- A play may stop at any intermediate position. Invalid starts have no plays. -/
inductive Reach (G : SimpleGraph V) (S H : Finset V) : Finset V → Prop where
  | refl (valid : WellFormed S H) : Reach G S H H
  | tail {K L : Finset V} (play : Reach G S H K) (step : Step G S K L) : Reach G S H L

def Finish (G : SimpleGraph V) (S H K : Finset V) : Prop :=
  Reach G S H K ∧ Terminal G S K

/-- Invalid starts score zero. With all holes or no holes the only play has
length zero, leaving respectively zero or S.card pegs. -/
noncomputable def f (G : SimpleGraph V) (S H : Finset V) : ℕ :=
  maxCount S.card fun n => ∃ K, Finish G S H K ∧ (pegs S K).card = n

/-- Best single-hole start, with zero for the empty board. -/
noncomputable def F (G : SimpleGraph V) (S : Finset V) : ℕ :=
  maxCount S.card fun n => ∃ x ∈ S, f G S {x} = n

def P (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ alpha G S ≤ f G S {x} + f G S {x, y}

def R (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ alpha G S ≤ 2 * f G S {x} + 1

def Q (G : SimpleGraph V) (S : Finset V) (s t y : V) : Prop :=
  s ∈ S ∧ t ∈ S ∧ y ∈ S ∧ s ≠ t ∧ s ≠ y ∧ t ≠ y ∧
  alpha G S ≤ f G S {s, t} + f G S {s, t, y} + 1

end FoolsSolitaire
