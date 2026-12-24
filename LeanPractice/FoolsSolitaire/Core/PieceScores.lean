module

public import LeanPractice.FoolsSolitaire.Core.ManyPieces
public import LeanPractice.FoolsSolitaire.Graph.Maxima

/-! # Simultaneous optimal endpoints on separated pieces -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {D H K : Finset V} {C : Finset (Finset V)}

theorem reach_holes_nonempty (play : Reach G D H K) (holes : H.Nonempty) :
    K.Nonempty := by
  cases play with
  | refl => exact holes
  | tail _ step =>
    obtain ⟨p, q, r, _, rfl⟩ := step
    exact ⟨p, Finset.mem_insert_self _ _⟩

private theorem piece_endpoint (conn : Connected G D) (valid : WellFormed D H)
    (start : H.Nonempty ∨ D.card = 1) :
    ∃ K, Reach G D H K ∧ Independent G D (pegs D K) ∧ (pegs D K).card = f G D H := by
  obtain ⟨K, ⟨play, term⟩, count⟩ := f_attained G valid
  refine ⟨K, play, ?_, count⟩
  rcases start with holes | one
  · exact term.independent conn (reach_holes_nonempty play holes)
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp one
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro u hu v hv adj
    exact adj.ne ((Finset.mem_singleton.mp (Finset.mem_sdiff.mp hu).1).trans
      (Finset.mem_singleton.mp (Finset.mem_sdiff.mp hv).1).symm)

/-- Each piece can attain its own score in the same independent position. -/
theorem piece_scores (sep : Separated G C) (conn : ∀ D ∈ C, Connected G D)
    (valid : WellFormed (carrier C) H)
    (start : ∀ D ∈ C, (H ∩ D).Nonempty ∨ D.card = 1) :
    ∃ K, Reach G (carrier C) H K ∧ Independent G (carrier C) (pegs (carrier C) K) ∧
      (pegs (carrier C) K).card = ∑ D ∈ C, f G D (H ∩ D) := by
  have available := fun D (hd : D ∈ C) =>
    piece_endpoint (conn D hd) Finset.inter_subset_right (start D hd)
  let ends := fun D => if hd : D ∈ C then (available D hd).choose else ∅
  have spec : ∀ D ∈ C, Reach G D (H ∩ D) (ends D) ∧
      Independent G D (pegs D (ends D)) ∧ (pegs D (ends D)).card = f G D (H ∩ D) := by
    intro D hd
    simpa only [ends, dite_eq_left hd] using (available D hd).choose_spec
  have plays := fun D (hd : D ∈ C) => (spec D hd).1
  have disj := fun A ha B hb ne => (sep A ha B hb ne).1
  let K := (H \ carrier C) ∪ C.biUnion ends
  refine ⟨K, reach_many disj (Finset.Subset.refl _) valid plays, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
  · have restrict : ∀ D ∈ C, ∀ x ∈ D, x ∉ K → x ∈ pegs D (ends D) := by
      intro D hd x hx out
      rw [← many_restrict disj plays hd]
      exact Finset.mem_sdiff.mpr ⟨hx, fun h => out (Finset.mem_inter.mp h).1⟩
    intro u hu v hv
    obtain ⟨su, nu⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨sv, nv⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨A, ha, ua⟩ := Finset.mem_biUnion.mp su
    obtain ⟨B, hb, vb⟩ := Finset.mem_biUnion.mp sv
    by_cases eq : A = B
    · subst B
      exact (spec A ha).2.1.2 u (restrict A ha u ua nu) v (restrict A ha v vb nv)
    · exact (sep A ha B hb eq).2 u ua v vb
  · refine (card_pegs_many disj (Finset.Subset.refl _) plays).trans ?_
    simp only [pegs, Finset.sdiff_self, Finset.empty_sdiff, Finset.card_empty, zero_add]
    exact Finset.sum_congr rfl fun D hd => (spec D hd).2.2

end FoolsSolitaire
