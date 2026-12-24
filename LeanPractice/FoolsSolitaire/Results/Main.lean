module

public import LeanPractice.FoolsSolitaire.Paired.Step
public import LeanPractice.FoolsSolitaire.Prescribed.Step
public import LeanPractice.FoolsSolitaire.Nested.Step
public import LeanPractice.FoolsSolitaire.Prescribed.LeafBound
public import LeanPractice.FoolsSolitaire.Branch.Step
public import LeanPractice.FoolsSolitaire.Induction.Assemble

/-! # Fool's solitaire on connected boards -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V]

theorem all_producers (G : SimpleGraph V) : Producers G :=
  ⟨prescribed_step, nested_step, leaf_bound_step, branch_step, pair_step⟩

variable {G : SimpleGraph V}

theorem paired_all (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P G S x y :=
  paired_of_producers (all_producers G) conn size

theorem paired_scores (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (ne : x ≠ y) :
    alpha G S ≤ f G S {x} + f G S {x, y} :=
  (paired_all S conn size x hx y hy ne).2.2.2

theorem fools_solitaire_bound (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card) :
    alpha G S ≤ 2 * F G S :=
  bound_of_producers (all_producers G) conn size

theorem fools_solitaire_ceiling (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card) :
    (alpha G S + 1) / 2 ≤ F G S := by
  have h := fools_solitaire_bound S conn size
  omega

end FoolsSolitaire
