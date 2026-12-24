module

public import LeanPractice.FoolsSolitaire.Branch.SplitPair
public import LeanPractice.FoolsSolitaire.Branch.SplitTriple
public import LeanPractice.FoolsSolitaire.Branch.SplitMixed
public import LeanPractice.FoolsSolitaire.Branch.Contacts

/-! # Returns on split remainders and the reduction to a leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c x : V}

theorem split_return (B : Finset V) (conn : Connected G B) (size : 2 ≤ B.card)
    (ih : Below G B) (hc : c ∈ B) (hx : x ∉ B) (xc : G.Adj x c)
    (split : 2 ≤ (largeParts G (B \ {c})).card ∨
      (largeParts G (B \ {c})).card = 1 ∧ ∃ r, {r} ∈ parts G (B \ {c})) :
    ∃ k, Return G B x c k ∧ alpha G (B \ {c}) ≤ 2 * k := by
  rcases split with many | ⟨one, single⟩
  · by_cases three : (largeParts G (B \ {c})).card = 3
    · exact split_triple_return B conn ih hc hx xc three
    · exact split_pair_return B conn ih hc hx xc (by omega)
  · exact split_mixed_return B conn size ih hc hx xc one single

omit [DecidableEq V] in
private theorem connected_of_one_large {H : Finset V}
    (one : (largeParts G H).card = 1) (none : ¬ ∃ r, {r} ∈ parts G H) :
    Connected G H := by
  classical
  obtain ⟨A, eq⟩ := Finset.card_eq_one.mp one
  have ha : A ∈ largeParts G H := by simp [eq]
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp (mem_largeParts.mp ha).1
  suffices H = A by rwa [this]
  refine Finset.Subset.antisymm ?_ sub
  intro v hv
  obtain ⟨D, hd, vd⟩ := part_exists G hv
  have big : 2 ≤ D.card := by
    have pos := Finset.card_pos.mpr ⟨v, vd⟩
    by_contra small
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
    exact none ⟨r, hd⟩
  have hD := mem_largeParts.mpr ⟨hd, big⟩
  rw [eq, Finset.mem_singleton] at hD
  exact hD ▸ vd

theorem branch_or_leaf (B : Finset V) (conn : Connected G B) (size : 2 ≤ B.card)
    (ih : Below G B) (om : Omissible G B c) (hx : x ∉ B) (xc : G.Adj x c) :
    BranchCase G B c x ∨ ∃ t, LeafAt G B c t := by
  by_cases zero : (largeParts G (B \ {c})).card = 0
  · exact .inl (.inr (.inl (branch_star B conn size om zero)))
  by_cases split : 2 ≤ (largeParts G (B \ {c})).card ∨
      (largeParts G (B \ {c})).card = 1 ∧ ∃ r, {r} ∈ parts G (B \ {c})
  · obtain ⟨k, ret, bound⟩ := split_return B conn size ih om.1 hx xc split
    rw [om.alpha_sdiff] at bound
    exact .inl (.inl ⟨k, ret, bound⟩)
  have one : (largeParts G (B \ {c})).card = 1 := by omega
  have rest := connected_of_one_large one (fun h => split (.inr ⟨one, h⟩))
  obtain ⟨t, ht, ct⟩ := connected_neighbor conn size om.1
  by_cases unique : ∀ v ∈ B, G.Adj c v → v = t
  · exact .inr ⟨t, ⟨om.1, ht, ct⟩, unique⟩
  push Not at unique
  obtain ⟨v, hv, cv, ne⟩ := unique
  exact .inl (branch_two_contacts B conn ih om hx xc rest
    (Finset.mem_sdiff.mpr ⟨hv, by simp [cv.ne.symm]⟩)
    (Finset.mem_sdiff.mpr ⟨ht, by simp [ct.ne.symm]⟩) ne cv ct)

end FoolsSolitaire
