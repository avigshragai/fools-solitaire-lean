module

public import LeanPractice.FoolsSolitaire.Induction.Contracts
public import LeanPractice.FoolsSolitaire.Results.FromPaired

/-! # Simultaneous induction from the five producers -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

theorem bundle_of_producers (p : Producers G) (conn : Connected G S) (size : 2 ≤ S.card) :
    Bundle G S := by
  revert conn size
  generalize h : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro conn size
    subst n
    have below : Below G S := by
      intro T _ connT sizeT lt
      exact ih T.card lt rfl connT sizeT
    have prescribed := p.prescribed S conn size below
    have nested := p.nested S conn size below
    have leaf := p.leaf S conn size below prescribed
    have branch := p.branch S conn size below leaf
    have pair := p.pair S conn size below prescribed
    exact ⟨pair, prescribed, nested, leaf, branch⟩

theorem paired_of_producers (p : Producers G) (conn : Connected G S) (size : 2 ≤ S.card) :
    PairBound G S :=
  (bundle_of_producers p conn size).1

theorem bound_of_producers (p : Producers G) (conn : Connected G S) (size : 2 ≤ S.card) :
    alpha G S ≤ 2 * F G S :=
  alpha_le_two_mul_F_of_P conn size (paired_of_producers p conn size)

end FoolsSolitaire
