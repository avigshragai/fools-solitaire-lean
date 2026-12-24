module

public import LeanPractice.FoolsSolitaire.Results.Disjoint
public import LeanPractice.FoolsSolitaire.Results.Main

/-! # Fool's solitaire on arbitrary finite boards -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem edgeless_score (S : Finset V) (ind : Independent G S S) (ne : S.Nonempty) :
    F G S = S.card - 1 := by
  obtain ⟨x, hx, opt⟩ := F_attained G ne
  have valid : {x} ⊆ S := Finset.singleton_subset_iff.mpr hx
  have terminal : Terminal G S {x} := by
    refine ⟨valid, ?_⟩
    rintro p q r ⟨_, hp, hq, _, _, _, _, epq, _⟩
    exact ind.2 p hp q hq epq
  rw [← opt, terminal.f_eq, pegs, Finset.card_sdiff_of_subset valid, Finset.card_singleton]

theorem fools_solitaire_general (S : Finset V) (size : 2 ≤ S.card) :
    alpha G S ≤ 2 * F G S := by
  by_cases zero : (largeParts G S).card = 0
  · obtain ⟨ind, count, _⟩ := large_zero zero
    rw [count, edgeless_score S ind (Finset.card_pos.mp (by omega))]
    omega
  obtain ⟨A, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨part, big⟩ := mem_largeParts.mp ha
  have conn := (mem_parts_iff.mp part).1
  obtain ⟨_, split, apart⟩ := part_split part
  obtain ⟨x, hx, opt⟩ := F_attained G conn.1
  have bound := fools_solitaire_bound A conn big
  have rest : alpha G (S \ A) ≤ (S \ A).card :=
    alpha_le fun _ hi => Finset.card_le_card hi.1
  have lifted := (score_with_full_side apart (Finset.singleton_subset_iff.mpr hx)).trans
    (f_le_F G (Finset.mem_union_left _ hx))
  rw [split, alpha_apart apart]
  omega

theorem fools_solitaire_general_ceiling (S : Finset V) (size : 2 ≤ S.card) :
    (alpha G S + 1) / 2 ≤ F G S := by
  have bound := fools_solitaire_general (G := G) S size
  omega

end FoolsSolitaire
