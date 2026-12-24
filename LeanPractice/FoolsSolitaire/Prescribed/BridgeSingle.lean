module

public import LeanPractice.FoolsSolitaire.Prescribed.Repair
public import LeanPractice.FoolsSolitaire.Openings.RootGroups

/-! # A prescribed opening with one leaf and one contact in the remaining board -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B : Finset V} {x z u v : V}

theorem prescribed_single_leaf (conn : Connected G S) (ih : Below G S) (hx : x ∈ S)
    (split : S \ {x} = B ∪ {z}) (sep : Apart G B {z}) (cb : Connected G B)
    (uv : Edge G B u v) (xu : G.Adj x u) (unique : ∀ a ∈ B, G.Adj x a → a = u) :
    R G S x := by
  have mem (a : V) : a ∈ S ∧ a ≠ x ↔ a ∈ B ∨ a = z := by
    simpa only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] using
      Finset.ext_iff.mp split a
  have sub : B ⊆ S := fun a ha => ((mem a).mpr (.inl ha)).1
  have out : x ∉ B := by grind
  obtain ⟨hz, zne⟩ := (mem z).mpr (.inr rfl)
  have xz := zne.symm
  have zo : z ∉ B := fun h => Finset.disjoint_left.mp sep.1 h (Finset.mem_singleton_self z)
  have board : S = insert z (insert x B) := by grind
  have away : ∀ a ∈ B, ¬ G.Adj z a :=
    fun a ha e => sep.2 a ha z (Finset.mem_singleton_self z) e.symm
  have only : ∀ a ∈ S, G.Adj z a → a = x := by
    intro a ha e
    have ne := e.ne
    have outside : a ∉ B := fun h => away a h e
    grind
  obtain ⟨a, ha, za⟩ := connected_neighbor conn
    (Finset.one_lt_card.mpr ⟨x, hx, z, hz, xz⟩) hz
  have zx : G.Adj z x := (only a ha za) ▸ za
  have alphaEq := alpha_leaf_exchange (show LeafAt G S z x from ⟨⟨hz, hx, zx⟩, only⟩)
  rw [show S \ {z, x} = B by grind] at alphaEq
  obtain ⟨hu, hv, edge⟩ := uv
  have size : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, edge.ne⟩
  have pair := ((below_piece ih cb sub hx out size).1 v hv u hu edge.ne.symm).2.2.2
  have first : Legal G S {x} v u x :=
    ⟨Finset.singleton_subset_iff.mpr hx, sub hv, sub hu, hx, edge.ne.symm,
      by grind, xu.ne.symm, edge.symm, xu.symm, by grind, by grind, by simp⟩
  have start : Reach G S {x} {v, u} := by
    simpa [jump] using (Reach.refl first.1).tail first.step
  -- Game I leaves only v vacant inside B.
  have gameI : 2 * f G B {v} ≤ 2 * f G S {x} := by
    have second : Legal G S {v, u} z x u :=
      ⟨start.wellFormed.2, hz, hx, sub hu, xz.symm, by grind, xu.ne, zx, xu,
        by grind, by grind, by simp⟩
    have play : Reach G S {x} {z, x, v} := by
      have holes : jump {v, u} z x u = {z, x, v} := by
        have := edge.ne
        unfold jump
        grind
      rw [← holes]
      exact start.tail second.step
    exact earn_after play sub (by grind) (by grind)
      (earn_opt cb (Finset.singleton_subset_iff.mpr hv) (.inl (Finset.singleton_nonempty v)))
  -- Game II keeps the tail occupied until the optimal play on B has finished.
  have gameII : f G B {v, u} ≤ f G S {x} := by
    have valid : WellFormed B {v, u} := by unfold WellFormed; grind
    obtain ⟨K, ⟨play, term⟩, count⟩ := f_attained G valid
    have ind := term.independent cb (reach_holes_nonempty play ⟨v, by simp⟩)
    have full : Reach G S {x} K := by
      have localPlay : Reach G B ({v, u} ∩ B) K := by
        rw [Finset.inter_eq_left.mpr valid]
        exact play
      have lifted := start.trans (localPlay.lift sub start.wellFormed.2)
      rwa [Finset.sdiff_eq_empty_iff_subset.mpr valid, Finset.empty_union] at lifted
    rw [← count]
    exact repair_leaf_tail board xz out zo zx away xu unique ⟨hu, hv, edge⟩ full
      play.wellFormed.2 ind
  exact ⟨hx, by omega⟩

end FoolsSolitaire
