module

public import LeanPractice.FoolsSolitaire.Results.Disconnected
public import LeanPractice.FoolsSolitaire.Results.Main

/-! # Terminal plays bounding every independent set -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem paired_witnesses (S : Finset V) (conn : Connected G S) (size : 2 ≤ S.card)
    (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ K L : Finset V, Reach G S {x} K ∧ Terminal G S K ∧
      Reach G S {x, y} L ∧ Terminal G S L ∧
      ∀ I : Finset V, Independent G S I →
        I.card ≤ (S \ K).card + (S \ L).card := by
  have one : WellFormed S {x} := Finset.singleton_subset_iff.mpr hx
  have two : WellFormed S {x, y} :=
    Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
  obtain ⟨K, first, scoreK⟩ := f_attained G one
  obtain ⟨L, second, scoreL⟩ := f_attained G two
  have bound := paired_scores S conn size x hx y hy ne
  rw [← scoreK, ← scoreL] at bound
  exact ⟨K, L, first.1, first.2, second.1, second.2,
    fun _ ind => ind.card_le_alpha.trans bound⟩

theorem solitaire_witness (S : Finset V) (size : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ K : Finset V, Reach G S {x} K ∧ Terminal G S K ∧
      ∀ I : Finset V, Independent G S I → I.card ≤ 2 * (S \ K).card := by
  obtain ⟨x, hx, best⟩ := F_attained G (Finset.card_pos.mp (show 0 < S.card by omega))
  have one : WellFormed S {x} := Finset.singleton_subset_iff.mpr hx
  obtain ⟨K, finish, score⟩ := f_attained G one
  have bound := fools_solitaire_general (G := G) S size
  rw [← best, ← score] at bound
  exact ⟨x, hx, K, finish.1, finish.2, fun _ ind => ind.card_le_alpha.trans bound⟩

end FoolsSolitaire
