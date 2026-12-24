import LeanPractice.FoolsSolitaire.Results.Scope

open FoolsSolitaire

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

example (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (ne : x ≠ y) :
    alpha G S ≤ f G S {x} + f G S {x,y} :=
  paired_scores (G := G) S conn size x hx y hy ne

example (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card) :
    alpha G S ≤ 2 * F G S :=
  fools_solitaire_bound (G := G) S conn size

example (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card) :
    (alpha G S + 1) / 2 ≤ F G S :=
  fools_solitaire_ceiling (G := G) S conn size

example (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ K L : Finset V, Reach G S {x} K ∧ Terminal G S K ∧
      Reach G S {x,y} L ∧ Terminal G S L ∧
      ∀ I : Finset V, Independent G S I →
        I.card ≤ (S \ K).card + (S \ L).card :=
  paired_witnesses (G := G) S conn size x hx y hy ne

example (S : Finset V) (size : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ K : Finset V, Reach G S {x} K ∧ Terminal G S K ∧
      ∀ I : Finset V, Independent G S I → I.card ≤ 2 * (S \ K).card :=
  solitaire_witness (G := G) S size

example (S : Finset V) (size : 2 ≤ S.card) : alpha G S ≤ 2 * F G S :=
  fools_solitaire_general (G := G) S size

example (S : Finset V) (size : 2 ≤ S.card) : (alpha G S + 1) / 2 ≤ F G S :=
  fools_solitaire_general_ceiling (G := G) S size

example : fourBoard = ({0,1,2,3} : Finset (Fin 4)) := rfl

example (i j : Fin 4) : fourCycle.Adj i j ↔ i.val % 2 ≠ j.val % 2 :=
  fourCycle_adj i j

example (i : Fin 4) : f fourCycle fourBoard {i} = 1 := fourCycle_one i

example : Connected fourCycle fourBoard ∧ alpha fourCycle fourBoard = 2 ∧
    F fourCycle fourBoard = 1 := fourCycle_sharp

example : ¬ P (⊥ : SimpleGraph (Fin 2)) {0,1} 0 1 := isolated_pair_failure

example : ¬ (alpha (⊥ : SimpleGraph (Fin 1)) {0} ≤
    2 * F (⊥ : SimpleGraph (Fin 1)) {0}) := singleton_failure

-- Record the exact definitions used in the public claims.
#print FoolsSolitaire.Connected
#print FoolsSolitaire.Independent
#print FoolsSolitaire.Legal
#print FoolsSolitaire.jump
#print FoolsSolitaire.Step
#print FoolsSolitaire.Reach
#print FoolsSolitaire.Terminal
#print FoolsSolitaire.Finish
#print FoolsSolitaire.alpha
#print FoolsSolitaire.f
#print FoolsSolitaire.F
#print FoolsSolitaire.P

#check FoolsSolitaire.paired_scores
#print axioms FoolsSolitaire.paired_scores
#check FoolsSolitaire.fools_solitaire_bound
#print axioms FoolsSolitaire.fools_solitaire_bound
#check FoolsSolitaire.fools_solitaire_ceiling
#print axioms FoolsSolitaire.fools_solitaire_ceiling
#check FoolsSolitaire.paired_witnesses
#print axioms FoolsSolitaire.paired_witnesses
#check FoolsSolitaire.solitaire_witness
#print axioms FoolsSolitaire.solitaire_witness
#check FoolsSolitaire.fools_solitaire_general
#print axioms FoolsSolitaire.fools_solitaire_general
#check FoolsSolitaire.fools_solitaire_general_ceiling
#print axioms FoolsSolitaire.fools_solitaire_general_ceiling
#check FoolsSolitaire.fourCycle_adj
#print axioms FoolsSolitaire.fourCycle_adj
#check FoolsSolitaire.fourCycle_one
#print axioms FoolsSolitaire.fourCycle_one
#check FoolsSolitaire.fourCycle_sharp
#print axioms FoolsSolitaire.fourCycle_sharp
#check FoolsSolitaire.isolated_pair_failure
#print axioms FoolsSolitaire.isolated_pair_failure
#check FoolsSolitaire.singleton_failure
#print axioms FoolsSolitaire.singleton_failure
