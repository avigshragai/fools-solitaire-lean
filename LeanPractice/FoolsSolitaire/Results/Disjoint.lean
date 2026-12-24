module

public import LeanPractice.FoolsSolitaire.Graph.Apart
public import LeanPractice.FoolsSolitaire.Core.Join

/-! # Extending a play by a full side -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A D H K : Finset V}

theorem finish_with_full_side (apart : Apart G A D) (valid : H ⊆ A)
    (finish : Finish G A H K) : Finish G (A ∪ D) H K := by
  have sub : A ⊆ A ∪ D := Finset.subset_union_left
  have play : Reach G A (H ∩ A) K := by
    rw [Finset.inter_eq_left.mpr valid]
    exact finish.1
  have lifted := play.lift sub (valid.trans sub)
  rw [Finset.sdiff_eq_empty_iff_subset.mpr valid, Finset.empty_union] at lifted
  refine ⟨lifted, lifted.wellFormed.2, ?_⟩
  rintro p q r ⟨_, hp, hq, _, pq, pr, qr, epq, eqr, op, oq, hole⟩
  have holes : K ⊆ A := finish.2.1
  have ra := holes hole
  have qa := (Finset.mem_union.mp hq).resolve_right fun hd => apart.2 r ra q hd eqr.symm
  have pa := (Finset.mem_union.mp hp).resolve_right fun hd => apart.2 q qa p hd epq.symm
  exact finish.2.2 p q r ⟨holes, pa, qa, ra, pq, pr, qr, epq, eqr, op, oq, hole⟩

theorem score_with_full_side (apart : Apart G A D) (valid : H ⊆ A) :
    f G A H + D.card ≤ f G (A ∪ D) H := by
  obtain ⟨K, finish, score⟩ := f_attained G valid
  have holes : K ⊆ A := finish.2.1
  calc
    f G A H + D.card = (pegs (A ∪ D) K).card := by
      rw [← score, pegs, pegs, Finset.card_sdiff_of_subset holes,
        Finset.card_sdiff_of_subset (holes.trans Finset.subset_union_left),
        Finset.card_union_of_disjoint apart.1]
      have := Finset.card_le_card holes
      omega
    _ ≤ f G (A ∪ D) H := (finish_with_full_side apart valid finish).le_f

end FoolsSolitaire
