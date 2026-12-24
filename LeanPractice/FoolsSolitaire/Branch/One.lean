module

public import LeanPractice.FoolsSolitaire.Branch.LeafBonus
public import LeanPractice.FoolsSolitaire.Branch.Inherit
public import LeanPractice.FoolsSolitaire.Branch.InheritStrict

/-! # The branch alternative at an omissible leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B D : Finset V} {c t x : V}

omit [DecidableEq V] in
private theorem sole_part (hne : D.Nonempty) (few : ¬ 2 ≤ (parts G D).card) :
    D ∈ parts G D := by
  classical
  obtain ⟨v, hv⟩ := hne
  obtain ⟨A, ha, _⟩ := part_exists G hv
  have eq : A = D := by
    refine Finset.Subset.antisymm (mem_parts_iff.mp ha).2.1 ?_
    intro w hw
    obtain ⟨C, hc, hwc⟩ := part_exists G hw
    have same : A = C := by
      by_contra ne
      exact few (Finset.one_lt_card.mpr ⟨A, ha, C, hc, ne⟩)
    rwa [same]
  exact eq ▸ ha

theorem branch_leaf_case (conn : Connected G B) (ih : Below G B) (lb : LeafBound G B)
    (leaf : LeafAt G B c t) (om : Omissible G B c) (hx : x ∉ B) (xc : G.Adj x c) :
    BranchCase G B c x := by
  obtain ⟨hc, ht, ct⟩ := leaf.1
  have bonus (score : f G B {c} + f G B {t} ≥ alpha G B + 1) : BranchCase G B c x :=
    Or.inr (Or.inl ⟨t, ht, ct, score⟩)
  by_cases empty : B \ {c, t} = ∅
  · apply bonus
    have board : B = {c, t} :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp empty)
        (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr ht))
    have ft := (k2_scores ct.symm).1
    rw [Finset.pair_comm] at ft
    rw [board, (k2_scores ct).1, ft, (k2_scores ct).2.2]
  by_cases many : 2 ≤ (parts G (B \ {c, t})).card
  · exact bonus (branch_leaf_many conn ih lb leaf om many)
  obtain ⟨size, sub, _, cd, ⟨p, hp, tp⟩, contacts⟩ :=
    leaf_piece_contact conn leaf om (sole_part (Finset.ne_empty_iff_nonempty.mp empty) many)
  by_cases unique : ∀ v ∈ B \ {c, t}, G.Adj t v → v = p
  · have op := contacts p hp tp
    have branch := (below_piece ih cd sub hc (by simp) size).2.2.2.2
    rcases branchBound_apply branch op (by simp : t ∉ B \ {c, t}) tp with
      ⟨k, ret, score⟩ | ⟨q, hq, pq, score⟩ |
      ⟨cj, i, hi, r, hr, q, hq, ir, iq, rqne, pi, pr, rq, _⟩
    · exact bonus (branch_inherit_return conn ih lb leaf om cd hp tp ret score)
    · exact bonus (branch_inherit_bonus conn ih lb leaf om cd hp tp hq pq score)
    · exact branch_inherit_strict conn ih lb leaf om hx xc cd hp tp unique op cj
        hi hr hq ir iq rqne pi pr rq
  · push Not at unique
    obtain ⟨u, hu, tu, ne⟩ := unique
    exact bonus (branch_leaf_multiple conn ih lb leaf om cd hu hp ne tu tp)

end FoolsSolitaire
