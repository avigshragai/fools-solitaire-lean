module

public import LeanPractice.FoolsSolitaire.Branch.Restrict
public import LeanPractice.FoolsSolitaire.Branch.Tools
public import LeanPractice.FoolsSolitaire.Openings.PivotTwo

/-! # Two components beyond a leaf and its neighbor -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B A E : Finset V} {c t p i r v : V} {k : ℕ}

private theorem leaf_single_part (leaf : LeafAt G B c t) : {c} ∈ parts G (B \ {t}) := by
  obtain ⟨⟨hc, _, ct⟩, only⟩ := leaf
  refine mem_parts_iff.mpr ⟨⟨Finset.singleton_nonempty c, ?_⟩,
    Finset.singleton_subset_iff.mpr (by simp [hc, ct.ne]), ?_⟩
  · rintro X sub ⟨u, hu⟩ ne
    exact (ne (Finset.Subset.antisymm sub
      (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (sub hu)) ▸ hu)))).elim
  · intro u hu w hw e
    obtain rfl := Finset.mem_singleton.mp hu
    exact ((Finset.mem_sdiff.mp hw).2
      (Finset.mem_singleton.mpr (only w (Finset.mem_sdiff.mp hw).1 e))).elim

theorem leaf_pair_options (conn : Connected G B) (ih : Below G B) (leaf : LeafAt G B c t)
    (ha : A ∈ largeParts G (B \ {c, t})) (he : E ∈ largeParts G (B \ {c, t}))
    (ne : A ≠ E) (cover : B \ {c, t} = A ∪ E)
    (tp : G.Adj t p) (pi : Edge G A p i) (tr : G.Adj t r) (rv : Edge G E r v) :
    f G A {p} + f G E {v} ≤ f G B {c} ∧ f G A {i} + f G E {r} ≤ f G B {c} := by
  have sep : Apart G A E :=
    parts_separated G _ A (mem_largeParts.mp ha).1 E (mem_largeParts.mp he).1 ne
  have del : B \ {c, t} = off B t {c} := by unfold off; grind
  rw [del] at ha he cover
  have empty (X : Finset V) : Apart G X ∅ := by simp [Apart]
  have ind : Independent G ∅ ∅ := ⟨Finset.empty_subset _, by simp⟩
  constructor
  · have first := pivot_two_order conn ih leaf.1.2.1 (leaf_single_part leaf)
      (Finset.mem_singleton_self c) leaf.1.2.2.symm (Finset.empty_subset _) (by simp)
      ha he tp pi tr rv (L := ∅) (by simp [cover]) sep (empty A) (empty E) ind
    simpa [f_all_holes] using first
  · have rev := pivot_two_order conn ih leaf.1.2.1 (leaf_single_part leaf)
      (Finset.mem_singleton_self c) leaf.1.2.2.symm (Finset.empty_subset _) (by simp)
      he ha tr rv tp pi (L := ∅) (by simp [cover, Finset.union_comm A E])
      (apart_symm sep) (empty E) (empty A) ind
    simpa [f_all_holes, Nat.add_comm] using rev

theorem leaf_pair_return (conn : Connected G B) (leaf : LeafAt G B c t)
    (ha : A ∈ parts G (B \ {c, t})) (he : E ∈ parts G (B \ {c, t}))
    (ne : A ≠ E) (cover : B \ {c, t} = A ∪ E)
    (ret : Return G A t p k) (hr : r ∈ E) (tr : G.Adj t r) :
    1 + k + f G E {r} ≤ f G B {c} := by
  obtain ⟨hc, ht, ct⟩ := leaf.1
  obtain ⟨_, sep, board, _⟩ := leaf_layout conn leaf
  rw [cover, apart_union_right] at sep
  have ea : Apart G E A := parts_separated G _ E he A ha ne.symm
  obtain ⟨ce, sub, _⟩ := mem_parts_iff.mp he
  have inside := sub hr
  have play : Reach G B {c} {t, r} :=
    (opening_step tr.symm ct.symm (Finset.mem_sdiff.mp inside).1 ht
      (Finset.singleton_subset_iff.mpr hc) (by grind) (by have := ct.ne; grind)
      (by simp) (by ext; simp [jump]; grind)).reach
  have fixed : Earn G {c} ∅ 2 := by
    have ind : Independent G {c} {c} := by
      refine ⟨Finset.Subset.refl _, ?_⟩
      intro u hu w hw e
      exact e.ne (by grind)
    simpa [pegs] using earn_fixed (G := G) (D := {c}) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have rest := earn_apart fixed
    (earn_opt ce (Finset.singleton_subset_iff.mpr hr) (.inl (Finset.singleton_nonempty r))) sep.2
  have finish := earn_batch (return_keep ret) rest (apart_union_left.mpr ⟨sep.1, ea⟩)
    (by have := ct.ne; grind)
  have eq : insert t (({c} : Finset V) ∪ E ∪ A) = B := by rw [cover] at board; grind
  rw [eq, Finset.empty_union] at finish
  have := earn_after_full play finish
  omega

end FoolsSolitaire
