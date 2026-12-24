module

public import LeanPractice.FoolsSolitaire.Prescribed.LeafPair

/-! # Two contacts in the component beyond a leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B A E : Finset V} {c t p r v i j q : V}

private theorem strict_opening (leaf : LeafAt G B c t)
    (sa : A ⊆ B \ {c, t}) (se : E ⊆ B \ {c, t}) (dis : Disjoint A E)
    (hp : p ∈ A) (tp : G.Adj t p) (tr : G.Adj t r) (rv : Edge G E r v)
    (hj : j ∈ A) (hq : q ∈ A) (qp : q ≠ p) (pj : G.Adj p j) (jq : G.Adj j q) :
    Reach G B {c} {p, q, j, t, v} := by
  obtain ⟨hc, ht, ct⟩ := leaf.1
  obtain ⟨hr, hv, edge⟩ := rv
  have dp := sa hp
  have dj := sa hj
  have dq := sa hq
  have dr := se hr
  have dv := se hv
  have apart := Finset.disjoint_left.mp dis
  have first : Step G B {c} {p, t} :=
    step_single_to_pair ⟨(Finset.mem_sdiff.mp dp).1, ht, tp.symm⟩ hc (by grind) ct.symm
  have second : Step G B {p, t} {q, j, t} :=
    opening_step jq.symm pj.symm (by grind) (by grind) first.reach.wellFormed.2
      (by grind) (by have := pj.ne; grind) (by simp) (by ext; simp [jump]; grind)
  have third : Step G B {q, j, t} {v, r, q, j} :=
    opening_step edge.symm tr.symm (by grind) (by grind) second.reach.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
  have fourth : Step G B {v, r, q, j} {p, q, j, t, v} :=
    opening_step tp.symm tr (by grind) ht third.reach.wellFormed.2
      (by have := pj.ne; grind) (by grind) (by simp) (by ext; simp [jump]; grind)
  exact ((first.reach.tail second).tail third).tail fourth

private theorem strict_keep {H : Finset V} {n : ℕ}
    (conn : Connected G B) (leaf : LeafAt G B c t)
    (play : Reach G B {c} (insert t H)) (sub : H ⊆ B \ {c, t})
    (rest : Earn G (B \ {c, t}) H n) : 2 + n ≤ 2 * f G B {c} := by
  have ind : Independent G {c} {c} := by
    refine ⟨Finset.Subset.refl _, ?_⟩
    intro a ha b hb e
    exact e.ne (by grind)
  have fixed : Earn G {c} ∅ 2 := by
    simpa [pegs] using earn_fixed (G := G) (D := {c}) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have both := earn_apart fixed rest (leaf_layout conn leaf).2.1
  have hc := leaf.1.1
  have ne := leaf.1.2.2.ne
  exact earn_after play (by grind) (by grind) (by grind) both

theorem leaf_pair_strict (conn : Connected G B) (ih : Below G B) (leaf : LeafAt G B c t)
    (ha : A ∈ largeParts G (B \ {c, t})) (he : E ∈ largeParts G (B \ {c, t}))
    (ne : A ≠ E) (cover : B \ {c, t} = A ∪ E)
    (hp : p ∈ A) (tp : G.Adj t p) (tr : G.Adj t r) (rv : Edge G E r v)
    (cj : Connected G (A \ {p}))
    (hi : i ∈ A \ {p}) (hj : j ∈ A \ {p}) (hq : q ∈ A \ {p})
    (ij : i ≠ j) (_iq : i ≠ q) (_jq : j ≠ q)
    (pi : G.Adj p i) (pj : G.Adj p j) (jq : G.Adj j q)
    (strict : 2 * f G (A \ {p}) {j} > alpha G A) :
    2 * f G B {c} ≥ 1 + alpha G A + alpha G E := by
  obtain ⟨pa, sizeA⟩ := mem_largeParts.mp ha
  obtain ⟨pe, sizeE⟩ := mem_largeParts.mp he
  obtain ⟨ca, sa, _⟩ := mem_parts_iff.mp pa
  obtain ⟨ce, se, _⟩ := mem_parts_iff.mp pe
  have sep := parts_separated G _ A pa E pe ne
  have ba := below_piece ih ca (sa.trans Finset.sdiff_subset) leaf.1.1 (by grind) sizeA
  have be := below_piece ih ce (se.trans Finset.sdiff_subset) leaf.1.1 (by grind) sizeE
  have ai := (Finset.mem_sdiff.mp hi).1
  have aj := (Finset.mem_sdiff.mp hj).1
  have aq := (Finset.mem_sdiff.mp hq).1
  have qp : q ≠ p := by grind
  have vi : 2 * f G A {i} > alpha G A := by
    have step := step_single_to_pair (G := G) ⟨aj, hp, pj.symm⟩ ai ij.symm pi
    exact lt_of_lt_of_le strict (earn_after step.reach Finset.sdiff_subset
      (by grind) (by grind) (earn_opt cj (Finset.singleton_subset_iff.mpr hj) (by simp)))
  have uw : alpha G A ≤ f G A {p} + f G A {q, j, p} + 1 := by
    have step := step_single_to_pair (G := G) ⟨aq, aj, jq.symm⟩ hp qp pj.symm
    have bound := ba.2.2.1 q aq j aj p hp jq.ne.symm qp pj.ne.symm
    exact bound.2.2.2.2.2.2.trans (Nat.add_le_add_right (Nat.add_le_add_right step.reach.f_le _) _)
  have keep : 1 + f G A {q, j, p} + f G E {v} ≤ f G B {c} := by
    have play := strict_opening leaf sa se sep.1 hp tp tr rv aj aq qp pj jq
    have av : ({q, j, p} : Finset V) ⊆ A :=
      Finset.insert_subset aq (Finset.insert_subset aj (Finset.singleton_subset_iff.mpr hp))
    have ev := Finset.singleton_subset_iff.mpr rv.2.1
    have rest := earn_apart (earn_opt ca av (by simp)) (earn_opt ce ev (by simp)) sep
    have sub := Finset.union_subset_union av ev
    rw [← cover] at rest sub
    have holes : ({p, q, j, t, v} : Finset V) = insert t ({q, j, p} ∪ {v}) := by
      ext
      simp [or_left_comm, or_comm]
    rw [holes] at play
    have total := strict_keep conn leaf play sub rest
    omega
  obtain ⟨uv, ir⟩ := leaf_pair_options conn ih leaf ha he ne cover tp ⟨hp, ai, pi⟩ tr rv
  have letters := (letters_edge ce be.1 rv).1
  by_cases h : f G A {p} ≥ 1 + f G A {q, j, p} <;> omega

end FoolsSolitaire
