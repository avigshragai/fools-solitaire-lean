module

public import LeanPractice.FoolsSolitaire.Core.Score
public import LeanPractice.FoolsSolitaire.Core.Terminal
public import LeanPractice.FoolsSolitaire.Core.Lift

/-! # Combining plays on disjoint boards -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S H A B K L : Finset V}

/-- Play first on A, then on B, retaining the original holes elsewhere. -/
theorem Reach.join (left : Reach G A (H ∩ A) K) (right : Reach G B (H ∩ B) L)
    (a : A ⊆ S) (b : B ⊆ S) (d : Disjoint A B) (valid : WellFormed S H) :
    Reach G S H ((H \ (A ∪ B)) ∪ K ∪ L) := by
  have first := left.lift a valid
  have away : ∀ x ∈ B, x ∉ A ∧ x ∉ K := by
    intro x hx
    have out : x ∉ A := fun ha => Finset.disjoint_left.mp d ha hx
    exact ⟨out, fun hk => out (left.wellFormed.2 hk)⟩
  have same : ((H \ A) ∪ K) ∩ B = H ∩ B := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx, (away x hx).1, (away x hx).2]
    · simp [hx]
  have frame : ((H \ A) ∪ K) \ B = (H \ (A ∪ B)) ∪ K := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx, (away x hx).2]
    · simp [hx]
  rw [← same] at right
  rw [← frame]
  exact first.trans (right.lift b first.wellFormed.2)

/-- The exterior contributes exactly its initial pegs. -/
theorem pegs_join (a : A ⊆ S) (b : B ⊆ S) (d : Disjoint A B)
    (k : K ⊆ A) (l : L ⊆ B) :
    pegs S ((H \ (A ∪ B)) ∪ K ∪ L) =
      pegs A K ∪ pegs B L ∪ pegs (S \ (A ∪ B)) H := by
  ext x
  have ax : x ∈ A → x ∈ S := fun h => a h
  have bx : x ∈ B → x ∈ S := fun h => b h
  have kx : x ∈ K → x ∈ A := fun h => k h
  have lx : x ∈ L → x ∈ B := fun h => l h
  have dx : x ∈ A → x ∉ B := fun h => Finset.disjoint_left.mp d h
  simp only [pegs, Finset.mem_sdiff, Finset.mem_union]
  grind

theorem card_pegs_join (a : A ⊆ S) (b : B ⊆ S) (d : Disjoint A B)
    (k : K ⊆ A) (l : L ⊆ B) :
    (pegs S ((H \ (A ∪ B)) ∪ K ∪ L)).card =
      (pegs A K).card + (pegs B L).card + (pegs (S \ (A ∪ B)) H).card := by
  have outside : Disjoint (pegs A K ∪ pegs B L) (pegs (S \ (A ∪ B)) H) := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    apply (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ho).1).2
    exact Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset hx
  rw [pegs_join a b d k l, Finset.card_union_of_disjoint outside,
    Finset.card_union_of_disjoint (d.mono (show pegs A K ⊆ A from Finset.sdiff_subset)
      (show pegs B L ⊆ B from Finset.sdiff_subset))]

variable (left : Reach G A (H ∩ A) K) (right : Reach G B (H ∩ B) L)
  (a : A ⊆ S) (b : B ⊆ S) (d : Disjoint A B) (valid : WellFormed S H)
  (ind : Independent G S (pegs A K ∪ pegs B L ∪ pegs (S \ (A ∪ B)) H))

include left right a b d valid ind

/-- Check independence in the ambient graph, including every crossing edge. -/
theorem Reach.join_finish : Finish G S H ((H \ (A ∪ B)) ∪ K ∪ L) := by
  have play := left.join right a b d valid
  rw [← pegs_join a b d left.wellFormed.2 right.wellFormed.2] at ind
  exact ⟨play, ind.terminal play.wellFormed.2⟩

theorem Reach.join_le_f :
    (pegs A K).card + (pegs B L).card + (pegs (S \ (A ∪ B)) H).card ≤ f G S H := by
  rw [← card_pegs_join a b d left.wellFormed.2 right.wellFormed.2]
  exact (left.join_finish right a b d valid ind).le_f

end FoolsSolitaire
