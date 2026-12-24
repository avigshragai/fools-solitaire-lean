module

public import LeanPractice.FoolsSolitaire.Openings.Pivot
public import LeanPractice.FoolsSolitaire.Openings.PivotTwo

/-! # Prescribed play at a leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S D : Finset V} {x a : V}

private theorem covered_parts (zero : (D \ carrier (largeParts G D)).card = 0) :
    parts G D = largeParts G D := by
  have cover := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp zero)
  ext A
  refine ⟨fun ha => ?_, fun h => (mem_largeParts.mp h).1⟩
  obtain ⟨ca, sub, _⟩ := mem_parts_iff.mp ha
  obtain ⟨u, hu⟩ := ca.1
  obtain ⟨B, hb, huB⟩ := Finset.mem_biUnion.mp (cover (sub hu))
  have eq : A = B := by
    by_contra ne
    exact Finset.disjoint_left.mp
      (parts_separated G D A ha B (mem_largeParts.mp hb).1 ne).1 hu huB
  exact eq.symm ▸ hb

private theorem leaf_part (leaf : LeafAt G S x a) : {x} ∈ parts G (S \ {a}) := by
  obtain ⟨⟨hx, _, adj⟩, only⟩ := leaf
  refine mem_parts_iff.mpr ⟨⟨Finset.singleton_nonempty x, ?_⟩,
    Finset.singleton_subset_iff.mpr (by simp [hx, adj.ne]), ?_⟩
  · rintro A sub ⟨u, hu⟩ ne
    exact (ne (Finset.Subset.antisymm sub
      (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (sub hu)) ▸ hu)))).elim
  · intro u hu v hv e
    obtain rfl := Finset.mem_singleton.mp hu
    exact ((Finset.mem_sdiff.mp hv).2
      (Finset.mem_singleton.mpr (only v (Finset.mem_sdiff.mp hv).1 e))).elim

theorem prescribed_leaf (conn : Connected G S) (ih : Below G S) (leaf : LeafAt G S x a) :
    R G S x ∧ (2 * f G S {x} < alpha G S →
      (parts G (S \ {x, a})).card = 2 ∧ ∀ A ∈ parts G (S \ {x, a}), 2 ≤ A.card) := by
  have hm := leaf_part leaf
  have ⟨hx, ha, adj⟩ := leaf.1
  have del : S \ {x, a} = off S a {x} := by unfold off; grind
  have exchange := alpha_leaf_exchange leaf
  rw [del] at exchange ⊢
  by_cases low : 2 * f G S {x} < alpha G S
  · have two : (largeParts G (off S a {x})).card = 2 := by
      by_contra ne
      by_cases zero : (largeParts G (off S a {x})).card = 0
      · have count := (large_zero zero).2.1
        rcases (off S a {x}).eq_empty_or_nonempty with empty | nonempty
        · have board := (rooted_split conn ha hm).1
          rw [empty, Finset.union_empty] at board
          have term : Terminal G S {x} := by
            refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
            rw [board]
            unfold Legal
            grind
          have score : f G S {x} = 1 := by
            rw [term.f_eq, pegs, show S \ {x} = {a} by have := adj.ne; grind]
            simp
          rw [count, empty, Finset.card_empty] at exchange
          omega
        · have score := pivot_fixed conn ih ha hm (Finset.mem_singleton_self x) adj.symm
            (Finset.empty_subset _) (by simp) (.inr (Finset.card_singleton x)) zero nonempty
          rw [f_full, Finset.card_singleton, Finset.insert_empty] at score
          have := Finset.card_pos.mpr nonempty
          omega
      · have score := pivot_grouped conn ih ha hm (Finset.mem_singleton_self x) adj.symm
          (Finset.empty_subset _) (by simp) (.inr (Finset.card_singleton x)) (by omega) ne
        rw [f_full, Finset.card_singleton, Finset.insert_empty] at score
        omega
    have score := pivot_two conn ih ha hm (Finset.mem_singleton_self x) adj.symm
      (Finset.empty_subset _) (by simp) (Finset.empty_subset _) (by simp) two
    simp only [Finset.insert_empty, f_all_holes] at score
    have cover := covered_parts (G := G) (D := off S a {x}) (by omega)
    refine ⟨⟨hx, by omega⟩, fun _ => ?_⟩
    rw [cover]
    exact ⟨two, fun _ h => (mem_largeParts.mp h).2⟩
  · exact ⟨⟨hx, by omega⟩, fun h => (low h).elim⟩

end FoolsSolitaire
