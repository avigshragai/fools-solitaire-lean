module

public import LeanPractice.FoolsSolitaire.Prescribed.LeafStrict

/-! # An omissible leaf cannot have a low score -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem leaf_low_impossible (B : Finset V) {c t : V}
    (conn : Connected G B) (ih : Below G B) (pre : PrescribedBound G B)
    (leaf : LeafAt G B c t) (om : Omissible G B c)
    (low : 2 * f G B {c} < alpha G B) : False := by
  obtain ⟨two, large⟩ := pre.2 c t leaf low
  obtain ⟨A, E, ne, eq⟩ := Finset.card_eq_two.mp two
  have pa : A ∈ parts G (B \ {c, t}) := by simp [eq]
  have pe : E ∈ parts G (B \ {c, t}) := by simp [eq]
  have ha := mem_largeParts.mpr ⟨pa, large A pa⟩
  have he := mem_largeParts.mpr ⟨pe, large E pe⟩
  have sa := (mem_parts_iff.mp pa).2.1
  have se := (mem_parts_iff.mp pe).2.1
  have cover : B \ {c, t} = A ∪ E := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset sa se)
    intro x hx
    obtain ⟨D, hd, xd⟩ := part_exists G hx
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Finset.mem_union_left _ xd
    · exact Finset.mem_union_right _ xd
  have score := (leaf_layout conn leaf).2.2.2
  rw [cover, alpha_apart (parts_separated G _ A pa E pe ne), ← Nat.add_assoc] at score
  rw [score] at low
  obtain ⟨na, ab, smallA, ca, ⟨p, hp, tp⟩, omA⟩ := leaf_piece_contact conn leaf om pa
  obtain ⟨neSize, eb, smallE, ce, ⟨r, hr, tr⟩, _⟩ := leaf_piece_contact conn leaf om pe
  have ba := ih A ab ca na (by omega)
  have be := ih E eb ce neSize (by omega)
  have outside : t ∉ A := fun ht => (Finset.mem_sdiff.mp (sa ht)).2 (by simp)
  obtain ⟨v, hv, adj⟩ := connected_neighbor ce neSize hr
  have rv : Edge G E r v := ⟨hr, hv, adj⟩
  rcases branchBound_apply ba.2.2.2.2 (omA p hp tp) outside tp with
    ⟨k, ret, bound⟩ | ⟨i, hi, pi, bonus⟩ |
    ⟨cj, i, hi, j, hj, q, hq, ij, iq, jq, pi, pj, edge, strict⟩
  · have play := leaf_pair_return conn leaf pa pe ne cover ret hr tr
    have prescribed := (be.2.1.1 r hr).2
    omega
  · obtain ⟨first, second⟩ := leaf_pair_options conn ih leaf ha he ne cover tp ⟨hp, hi, pi⟩ tr rv
    have letters := (letters_edge ce be.1 rv).1
    omega
  · exact low.not_ge (leaf_pair_strict conn ih leaf ha he ne cover hp tp tr rv
      cj hi hj hq ij iq jq pi pj edge strict)

end FoolsSolitaire
