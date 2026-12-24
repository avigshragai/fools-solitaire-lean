module

public import LeanPractice.FoolsSolitaire.Leaf.Repair
public import LeanPractice.FoolsSolitaire.Graph.Exchange

/-! # Restriction beyond an omissible leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B A : Finset V} {c t : V}

theorem omissible_leaf_core (conn : Connected G B) (leaf : LeafAt G B c t)
    (om : Omissible G B c) :
    Connected G (B \ {c}) ∧ RootedAt G t (B \ {c, t}) ∧
    alpha G B = 1 + alpha G (B \ {c, t}) ∧ alpha G (B \ {c}) = alpha G B ∧
    Compulsory G (B \ {c}) t := by
  obtain ⟨root, _, _, eq⟩ := leaf_layout conn leaf
  refine ⟨leaf_delete_connected conn leaf, root, eq, om.alpha_sdiff,
    Finset.mem_sdiff.mpr ⟨leaf.1.2.1, by simp [leaf.1.2.2.ne.symm]⟩, ?_⟩
  intro I hi
  by_contra out
  have smaller : Independent G (B \ {c, t}) I := by
    refine ⟨?_, hi.1.2⟩
    intro v hv
    have := hi.1.1 hv
    grind
  have bound := smaller.card_le_alpha
  rw [hi.2, om.alpha_sdiff, eq] at bound
  omega

theorem leaf_piece_contact (conn : Connected G B) (leaf : LeafAt G B c t)
    (om : Omissible G B c) (ha : A ∈ parts G (B \ {c, t})) :
    2 ≤ A.card ∧ A ⊆ B ∧ A.card + 2 ≤ B.card ∧ Connected G A ∧
    (∃ p ∈ A, G.Adj t p) ∧ ∀ p ∈ A, G.Adj t p → Omissible G A p := by
  obtain ⟨ch, root, _, _, forced⟩ := omissible_leaf_core conn leaf om
  have del : (B \ {c}) \ {t} = B \ {c, t} := by ext; grind
  have part : A ∈ parts G ((B \ {c}) \ {t}) := by rwa [del]
  obtain ⟨ca, sub, _⟩ := mem_parts_iff.mp ha
  refine ⟨compulsory_part_card_ge_two ch forced part, sub.trans Finset.sdiff_subset,
    ?_, ca, (rooted_iff.mp root).2 A ha,
    fun _ hp e => compulsory_contact_omissible forced part hp e⟩
  have bound := Finset.card_le_card sub
  rw [← del, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem forced.1,
    Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem om.1] at bound
  have pos := Finset.card_pos.mpr (show (B \ {c}).Nonempty from ch.1)
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem om.1] at pos
  omega

end FoolsSolitaire
