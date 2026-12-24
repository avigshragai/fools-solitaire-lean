module

public import LeanPractice.FoolsSolitaire.Core.Model
public import Mathlib.Data.Finset.Card

/-!
# Legal jumps and plays

Each jump preserves well-formedness and removes one peg. Plays compose
at a shared position without requiring terminality.
-/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S H K L : Finset V} {p q r x : V}

theorem jump_eq (H : Finset V) (p q r : V) :
    jump H p q r = (H \ {r}) ∪ {p, q} := by
  ext x
  simp only [jump, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_singleton]
  tauto

theorem jump_frame (hp : x ≠ p) (hq : x ≠ q) (hr : x ≠ r) :
    x ∈ jump H p q r ↔ x ∈ H := by
  simp [jump, hp, hq, hr]

theorem Legal.wellFormed_jump (h : Legal G S H p q r) :
    WellFormed S (jump H p q r) := by
  obtain ⟨valid, hp, hq, _⟩ := h
  intro x hx
  simp only [jump, Finset.mem_insert, Finset.mem_erase] at hx
  rcases hx with rfl | rfl | ⟨_, hx⟩
  · exact hp
  · exact hq
  · exact valid hx

theorem Legal.card_jump (h : Legal G S H p q r) :
    (jump H p q r).card = H.card + 1 := by
  obtain ⟨_, _, _, _, hpq, _, _, _, _, hp, hq, hr⟩ := h
  have np : p ∉ insert q (H.erase r) := by simp [hpq, hp]
  have nq : q ∉ H.erase r := by simp [hq]
  rw [jump, Finset.card_insert_of_notMem np, Finset.card_insert_of_notMem nq,
    Finset.card_erase_add_one hr]

theorem Legal.step (h : Legal G S H p q r) : Step G S H (jump H p q r) :=
  ⟨p, q, r, h, rfl⟩

theorem Step.wellFormed (h : Step G S H K) : WellFormed S H ∧ WellFormed S K := by
  obtain ⟨_, _, _, legal, rfl⟩ := h
  exact ⟨legal.1, legal.wellFormed_jump⟩

theorem Step.card_holes (h : Step G S H K) : K.card = H.card + 1 := by
  obtain ⟨_, _, _, legal, rfl⟩ := h
  exact legal.card_jump

theorem Step.card_pegs (h : Step G S H K) :
    (pegs S K).card + 1 = (pegs S H).card := by
  obtain ⟨start, finish⟩ := h.wellFormed
  have bound := Finset.card_le_card (show K ⊆ S from finish)
  have count := h.card_holes
  unfold pegs
  rw [Finset.card_sdiff_of_subset finish, Finset.card_sdiff_of_subset start]
  omega

theorem Step.reach (h : Step G S H K) : Reach G S H K :=
  .tail (.refl h.wellFormed.1) h

theorem Reach.wellFormed (h : Reach G S H K) : WellFormed S H ∧ WellFormed S K := by
  induction h with
  | refl valid => exact ⟨valid, valid⟩
  | tail _ step ih => exact ⟨ih.1, step.wellFormed.2⟩

theorem Reach.trans (first : Reach G S H K) (second : Reach G S K L) :
    Reach G S H L := by
  induction second with
  | refl _ => exact first
  | tail _ step ih => exact ih.tail step

end FoolsSolitaire
