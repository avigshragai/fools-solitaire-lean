module

public import LeanPractice.FoolsSolitaire.Prescribed.BridgeSingle
public import LeanPractice.FoolsSolitaire.Prescribed.Geometry

/-! # Prescribed openings when all edges at the hole are bridges -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B L : Finset V} {x u v : V}

private theorem many_leaves (conn : Connected G S) (size : 2 ≤ S.card)
    (ih : Below G S) (hx : x ∈ S) (split : S \ {x} = B ∪ L)
    (sep : Apart G B L) (ind : Independent G L L) (cb : Connected G B)
    (xu : G.Adj x u) (uv : Edge G B u v) (many : 2 ≤ L.card) : R G S x := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  have mem (a : V) : a ∈ S ∧ a ≠ x ↔ a ∈ B ∨ a ∈ L := by
    simpa only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] using
      Finset.ext_iff.mp split a
  have sub : B ⊆ S := by grind
  have out : x ∉ B := by grind
  have zs : z ∈ S := by grind
  have zo : z ∉ B := fun h => Finset.disjoint_left.mp sep.1 h hz
  have only : ∀ a ∈ S, G.Adj z a → a = x := by
    intro a ha za
    have nb : a ∉ B := fun h => sep.2 a h z hz za.symm
    have nl : a ∉ L := fun h => ind.2 z hz a h za
    grind
  obtain ⟨a, ha, za⟩ := connected_neighbor conn size zs
  have zx : G.Adj z x := (only a ha za) ▸ za
  have leaf : LeafAt G S z x := ⟨⟨zs, hx, zx⟩, only⟩
  have rest := apart_subset_right sep (Finset.erase_subset z L)
  have fixed : Independent G (L.erase z) (L.erase z) :=
    ⟨Finset.Subset.refl _, fun b hb c hc =>
      ind.2 b (Finset.mem_erase.mp hb).2 c (Finset.mem_erase.mp hc).2⟩
  have count := Finset.card_erase_of_mem hz
  have alphaEq : alpha G S = alpha G B + L.card := by
    rw [alpha_leaf_exchange leaf, show S \ {z, x} = B ∪ L.erase z by grind,
      alpha_apart rest]
    have eq := le_antisymm (alpha_le fun _ hi => Finset.card_le_card hi.1)
      fixed.card_le_alpha
    omega
  obtain ⟨hu, hv, edge⟩ := uv
  have big : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, edge.ne⟩
  have bound := ((below_piece ih cb sub hx out big).2.1.1 v hv).2
  have first : Legal G S {x} v u x :=
    ⟨Finset.singleton_subset_iff.mpr hx, sub hv, sub hu, hx, edge.ne.symm,
      by grind, xu.ne.symm, edge.symm, xu.symm, by grind, by grind, by simp⟩
  have start : Reach G S {x} {v, u} := by simpa [jump] using first.step.reach
  have second : Legal G S {v, u} z x u :=
    ⟨start.wellFormed.2, zs, hx, sub hu, zx.ne, by grind, xu.ne, zx, xu,
      by grind, by grind, by simp⟩
  have play : Reach G S {x} {z, x, v} := by
    have holes : jump {v, u} z x u = {z, x, v} := by
      have := edge.ne
      unfold jump
      grind
    rw [← holes]
    exact start.tail second.step
  have leaves : Earn G (L.erase z) ∅ (2 * (L.erase z).card) := by
    have full : pegs (L.erase z) ∅ = L.erase z := by simp [pegs]
    exact ⟨∅, .refl (by simp [WellFormed]), by rw [full]; exact fixed, by rw [full]⟩
  have opt := earn_opt cb (Finset.singleton_subset_iff.mpr hv) (.inl (Finset.singleton_nonempty v))
  have score := earn_after play (by grind) (by grind) (by grind) (earn_apart opt leaves rest)
  exact ⟨hx, by omega⟩

theorem prescribed_bridges (conn : Connected G S) (size : 2 ≤ S.card) (ih : Below G S)
    (hx : x ∈ S) (single : ¬ TwoAt G S x) (nonleaf : ∀ t, ¬ LeafAt G S x t) :
    R G S x := by
  have restore : insert x (S \ {x}) = S := by grind
  have root : RootedAt G x (S \ {x}) := ⟨by simp, by rwa [restore]⟩
  by_cases k : (largeParts G (S \ {x})).card = 1
  · obtain ⟨B, L, u, v, hb, xu, uv, _, split, sep, _, ind⟩ := large_one root k
    have part := (mem_largeParts.mp hb).1
    have cb := (mem_parts_iff.mp part).1
    have unique : ∀ a ∈ B, G.Adj x a → a = u := by
      intro a ha xa
      by_contra ne
      exact single ⟨B, part, a, ha, u, uv.1, ne, xa, xu⟩
    by_cases empty : L = ∅
    · have us := (Finset.mem_sdiff.mp ((mem_parts_iff.mp part).2.1 uv.1)).1
      refine (nonleaf u ⟨⟨hx, us, xu⟩, ?_⟩).elim
      intro a ha xa
      have := xa.ne
      exact unique a (by grind) xa
    by_cases one : L.card = 1
    · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp one
      exact prescribed_single_leaf conn ih hx split sep cb uv xu unique
    have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp empty)
    exact many_leaves conn size ih hx split sep ind cb xu uv (by omega)
  obtain ⟨_, K, play, hole, ind, score⟩ := rooted_batch ih hx Finset.sdiff_subset root k
  rw [restore] at play
  have same : pegs (S \ {x}) K = pegs S K := by unfold pegs; grind
  rw [same] at ind score
  have finalInd : Independent G S (pegs S K) := ⟨Finset.sdiff_subset, ind.2⟩
  have finish : Finish G S {x} K := ⟨play, finalInd.terminal play.wellFormed.2⟩
  exact ⟨hx, (alpha_delete_one G S x).trans
    (Nat.add_le_add_right (score.trans (Nat.mul_le_mul_left _ finish.le_f)) _)⟩

end FoolsSolitaire
