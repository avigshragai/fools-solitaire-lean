module

public import LeanPractice.FoolsSolitaire.Leaf.NeighborSmall

/-! # Paired scores at a leaf and its neighbor -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x s : V}

theorem leaf_neighbor (conn : Connected G S) (ih : Below G S)
    (pres : PrescribedBound G S) (leaf : LeafAt G S x s) : P G S x s := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have ne := xs.ne
  obtain ⟨root, _, _, al⟩ := leaf_layout conn leaf
  have start : Reach G S {x, s} {x, s} :=
    .refl (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hs))
  by_cases zero : (largeParts G (S \ {x, s})).card = 0
  · obtain ⟨ind, score, _⟩ := large_zero zero
    have i := f_positive G (Finset.singleton_subset_iff.mpr hx)
      ⟨s, Finset.mem_sdiff.mpr ⟨hs, by simp [ne.symm]⟩⟩
    have ii := Finish.le_f (show Finish G S {x, s} {x, s} from
      ⟨start, (show Independent G S (pegs S {x, s}) from
        ⟨Finset.sdiff_subset, ind.2⟩).terminal start.wellFormed.2⟩)
    unfold pegs at ii
    exact ⟨hx, hs, ne, by omega⟩
  by_cases one : (largeParts G (S \ {x, s})).card = 1
  · exact leaf_neighbor_one conn ih leaf one
  by_cases two : (largeParts G (S \ {x, s})).card = 2
  · exact leaf_neighbor_two conn ih leaf two
  have i : alpha G S ≤ 2 * f G S {x} := by
    by_contra! low
    obtain ⟨count, big⟩ := pres.2 x s leaf low
    exact two ((congrArg Finset.card (Finset.filter_true_of_mem big)).trans count)
  -- The batch returns s vacant, and x stays vacant throughout.
  have ii : alpha G (S \ {x, s}) ≤ 2 * f G S {x, s} := by
    obtain ⟨_, K, play, hole, ind, bound⟩ := rooted_batch ih hs Finset.sdiff_subset root one
    have eq : pegs (insert s (S \ {x, s})) K = pegs (S \ {x, s}) K := by
      unfold pegs
      grind
    have earn : Earn G (insert s (S \ {x, s})) {s} (alpha G (S \ {x, s})) := by
      refine ⟨K, play, ?_⟩
      rw [eq]
      exact ⟨⟨ind.1.trans (Finset.subset_insert _ _), ind.2⟩, bound⟩
    exact earn_after start (Finset.insert_subset hs Finset.sdiff_subset)
      (by grind) (by grind) earn
  exact ⟨hx, hs, ne, by omega⟩

end FoolsSolitaire
