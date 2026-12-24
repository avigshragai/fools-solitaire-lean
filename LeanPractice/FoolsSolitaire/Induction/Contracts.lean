module

public import LeanPractice.FoolsSolitaire.Graph.Components
public import LeanPractice.FoolsSolitaire.Graph.Independence
public import LeanPractice.FoolsSolitaire.Branch.Return

/-! # Contracts for simultaneous induction on board size -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V]

def PairBound (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → P G S u v

def PrescribedBound (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ u ∈ S, R G S u) ∧
  ∀ c t, LeafAt G S c t → 2 * f G S {c} < alpha G S →
    (parts G (S \ {c, t})).card = 2 ∧ ∀ A ∈ parts G (S \ {c, t}), 2 ≤ A.card

def NestedBound (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ S, s ≠ t → s ≠ y → t ≠ y → Q G S s t y

def LeafBound (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ c t, LeafAt G S c t → alpha G (S \ {c}) ≤ 2 * f G S {c}

def BranchBound (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ c, Omissible G S c → ∀ x ∉ S, G.Adj x c →
    let b := alpha G S
    let H := S \ {c}
    (∃ k, Return G S x c k ∧ 2 * k ≥ b) ∨
    (∃ t ∈ S, G.Adj c t ∧ f G S {c} + f G S {t} ≥ b + 1) ∨
    (Connected G H ∧
      ∃ i ∈ H, ∃ r ∈ H, ∃ q ∈ H,
        i ≠ r ∧ i ≠ q ∧ r ≠ q ∧ G.Adj c i ∧ G.Adj c r ∧ G.Adj r q ∧
        2 * f G H {r} > b)

def Bundle (G : SimpleGraph V) (S : Finset V) : Prop :=
  PairBound G S ∧ PrescribedBound G S ∧ NestedBound G S ∧ LeafBound G S ∧ BranchBound G S

def Below (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ T ⊆ S, Connected G T → 2 ≤ T.card → T.card < S.card → Bundle G T

/-- Each field lists the bounds it may use on the current board. -/
structure Producers (G : SimpleGraph V) : Prop where
  prescribed : ∀ S, Connected G S → 2 ≤ S.card → Below G S → PrescribedBound G S
  nested : ∀ S, Connected G S → 2 ≤ S.card → Below G S → NestedBound G S
  leaf : ∀ S, Connected G S → 2 ≤ S.card → Below G S → PrescribedBound G S → LeafBound G S
  branch : ∀ S, Connected G S → 2 ≤ S.card → Below G S → LeafBound G S → BranchBound G S
  pair : ∀ S, Connected G S → 2 ≤ S.card → Below G S → PrescribedBound G S → PairBound G S

variable {G : SimpleGraph V} {S : Finset V}

theorem pairBound_apply (h : PairBound G S) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) : P G S u v :=
  h u hu v hv hne

theorem branchBound_apply (h : BranchBound G S) {c x : V} (hc : Omissible G S c)
    (hx : x ∉ S) (hxc : G.Adj x c) :
    (∃ k, Return G S x c k ∧ 2 * k ≥ alpha G S) ∨
    (∃ t ∈ S, G.Adj c t ∧ f G S {c} + f G S {t} ≥ alpha G S + 1) ∨
    (Connected G (S \ {c}) ∧
      ∃ i ∈ S \ {c}, ∃ r ∈ S \ {c}, ∃ q ∈ S \ {c},
        i ≠ r ∧ i ≠ q ∧ r ≠ q ∧ G.Adj c i ∧ G.Adj c r ∧ G.Adj r q ∧
        2 * f G (S \ {c}) {r} > alpha G S) :=
  h c hc x hx hxc

end FoolsSolitaire
