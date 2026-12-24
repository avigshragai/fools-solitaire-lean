module

public import LeanPractice.FoolsSolitaire.Results.Disconnected

/-! # Boundary examples for connectedness and board size -/

@[expose] public section

namespace FoolsSolitaire

private theorem edgeless_alpha {V : Type*} (S : Finset V) :
    alpha (⊥ : SimpleGraph V) S = S.card := by
  classical
  have ind : Independent (⊥ : SimpleGraph V) S S := ⟨Finset.Subset.refl _, by simp⟩
  exact le_antisymm (alpha_le fun _ hi => Finset.card_le_card hi.1) ind.card_le_alpha

theorem isolated_pair_failure : ¬ P (⊥ : SimpleGraph (Fin 2)) {0,1} 0 1 := by
  have term : Terminal (⊥ : SimpleGraph (Fin 2)) {0,1} {0} := by
    refine ⟨by simp [WellFormed], ?_⟩
    rintro p q r ⟨_, _, _, _, _, _, _, edge, _⟩
    exact edge
  have size : alpha (⊥ : SimpleGraph (Fin 2)) {0,1} = 2 := by
    rw [edgeless_alpha]
    decide
  have one : f (⊥ : SimpleGraph (Fin 2)) {0,1} {0} = 1 := by
    rw [term.f_eq]
    decide
  intro h
  have bound := h.2.2.2
  rw [size, one, f_all_holes] at bound
  omega

theorem singleton_failure : ¬ (alpha (⊥ : SimpleGraph (Fin 1)) {0} ≤
    2 * F (⊥ : SimpleGraph (Fin 1)) {0}) := by
  have ind : Independent (⊥ : SimpleGraph (Fin 1)) {0} {0} :=
    ⟨Finset.Subset.refl _, by simp⟩
  rw [edgeless_alpha, edgeless_score _ ind (Finset.singleton_nonempty _),
    Finset.card_singleton]
  decide

end FoolsSolitaire
