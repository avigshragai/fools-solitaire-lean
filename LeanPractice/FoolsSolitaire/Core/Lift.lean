module

public import LeanPractice.FoolsSolitaire.Core.Play

/-! # Playing on a smaller board while fixing the exterior -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S D H J K : Finset V}

private theorem restore_start (H D : Finset V) :
    (H \ D) ∪ (H ∩ D) = H := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- The same jump works at any intermediate position with the exterior fixed. -/
theorem Step.lift_union (step : Step G D J K) (sub : D ⊆ S) (valid : WellFormed S H) :
    Step G S ((H \ D) ∪ J) ((H \ D) ∪ K) := by
  obtain ⟨p, q, r, legal, rfl⟩ := step
  obtain ⟨localValid, hp, hq, hr, pq, pr, qr, epq, eqr, np, nq, hole⟩ := legal
  have start : WellFormed S ((H \ D) ∪ J) := by
    intro x hx
    rcases Finset.mem_union.mp hx with outside | inside
    · exact valid (Finset.mem_sdiff.mp outside).1
    · exact sub (localValid inside)
  refine ⟨p, q, r, ⟨start, sub hp, sub hq, sub hr, pq, pr, qr, epq, eqr,
    by simp [hp, np], by simp [hq, nq], Finset.mem_union_right _ hole⟩, ?_⟩
  ext x
  by_cases hx : x = r
  · subst x
    simp [jump, hr, Ne.symm pr, Ne.symm qr]
  · simp only [jump, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto

/-- Lift a single step from the restriction of the global holes. -/
theorem Step.lift (step : Step G D (H ∩ D) K) (sub : D ⊆ S) (valid : WellFormed S H) :
    Step G S H ((H \ D) ∪ K) := by
  simpa only [restore_start] using step.lift_union sub valid

/-- Replay a finite play on the ambient board. Cross-boundary moves may remain. -/
theorem Reach.lift (play : Reach G D (H ∩ D) K) (sub : D ⊆ S) (valid : WellFormed S H) :
    Reach G S H ((H \ D) ∪ K) := by
  induction play with
  | refl _ =>
    rw [restore_start]
    exact .refl valid
  | tail _ step ih => exact ih.tail (step.lift_union sub valid)

end FoolsSolitaire
