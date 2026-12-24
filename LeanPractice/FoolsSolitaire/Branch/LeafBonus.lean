module

public import LeanPractice.FoolsSolitaire.Branch.Restrict
public import LeanPractice.FoolsSolitaire.Branch.Tools

/-! # Keeping the leaf in branch openings -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B D J H : Finset V} {c t p u q : V}

private theorem keep_single_leaf (G : SimpleGraph V) (c : V) : Earn G {c} ∅ 2 := by
  simpa [pegs] using earn_fixed (G := G) (D := {c}) (H := ∅)
    (Finset.empty_subset _) (by simp [Independent, pegs])

theorem branch_leaf_many (conn : Connected G B) (ih : Below G B) (lb : LeafBound G B)
    (leaf : LeafAt G B c t) (om : Omissible G B c)
    (many : 2 ≤ (parts G (B \ {c, t})).card) :
    f G B {c} + f G B {t} ≥ alpha G B + 1 := by
  obtain ⟨root, sep, board, eq⟩ := leaf_layout conn leaf
  have allLarge : largeParts G (B \ {c, t}) = parts G (B \ {c, t}) :=
    Finset.filter_true_of_mem fun _ ha => (leaf_piece_contact conn leaf om ha).1
  have batch := rooted_batch ih leaf.1.2.1 Finset.sdiff_subset root
    (by rw [allLarge]; omega)
  have finish := earn_batch batch (keep_single_leaf G c) sep
    (by simp [leaf.1.2.2.ne.symm])
  have layout : insert t ({c} ∪ (B \ {c, t})) = B := by grind
  rw [layout] at finish
  have right := earn_after_full (Reach.refl (Finset.singleton_subset_iff.mpr leaf.1.2.1)) finish
  have left := lb c t leaf
  rw [om.alpha_sdiff] at left
  omega

private theorem keep_after_opening (sep : Apart G {c} D) (sub : {c} ∪ D ⊆ B)
    (outside : B \ ({c} ∪ D) ⊆ {t}) (out : t ∉ {c} ∪ D)
    (cd : Connected G D) (valid : J ⊆ D) (holes : J.Nonempty)
    (play : Reach G B H (insert t J)) :
    1 + f G D J ≤ f G B H := by
  have finish := earn_apart (keep_single_leaf G c) (earn_opt cd valid (.inl holes)) sep
  rw [Finset.empty_union] at finish
  have bound := earn_after play sub (by grind) (by grind) finish
  omega

private theorem contact_openings (conn : Connected G B) (ih : Below G B)
    (leaf : LeafAt G B c t) (cd : Connected G (B \ {c, t}))
    (hp : p ∈ B \ {c, t}) (hu : u ∈ B \ {c, t}) (hq : q ∈ B \ {c, t})
    (pu : p ≠ u) (pq : p ≠ q) (tp : G.Adj t p) (tu : G.Adj t u) (uq : G.Adj u q) :
    f G B {c} + f G B {t} ≥ alpha G B + 1 := by
  obtain ⟨hc, ht, ct⟩ := leaf.1
  have nct := ct.ne
  obtain ⟨_, sep, _, eq⟩ := leaf_layout conn leaf
  have keep := keep_after_opening (B := B) (t := t) sep (by grind) (by grind) (by grind) cd
    (J := {p}) (by grind) (by simp) (H := {c})
  have first : Step G B {c} {t, p} :=
    opening_step tp.symm ct.symm (Finset.mem_sdiff.mp hp).1 ht
      (by grind) (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
  have second : Step G B {t} {q, u} :=
    opening_step uq.symm tu.symm (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hu).1
      (by grind) (by grind) (by grind) (by simp) (by simp [jump])
  have third : Step G B {q, u} {t, p, q} :=
    opening_step tp.symm tu (Finset.mem_sdiff.mp hp).1 ht
      second.wellFormed.2 (by grind) (by grind) (by simp)
      (by have := uq.ne; ext; simp [jump]; grind)
  have left := keep first.reach
  have valid : ({p, q} : Finset V) ⊆ B \ {c, t} := by grind
  have right := keep_after_opening sep (by grind) (by grind) (by grind) cd valid
    (by simp) (second.reach.tail third)
  have size : 2 ≤ (B \ {c, t}).card := by
    simpa [pq] using Finset.card_le_card valid
  have pair := (below_piece ih cd Finset.sdiff_subset hc (by simp) size).1
  have bound := (pairBound_apply pair hp hq pq).2.2.2
  omega

theorem branch_leaf_multiple (conn : Connected G B) (ih : Below G B) (_lb : LeafBound G B)
    (leaf : LeafAt G B c t) (om : Omissible G B c) (cd : Connected G (B \ {c, t}))
    (hp : p ∈ B \ {c, t}) (hu : u ∈ B \ {c, t}) (ne : p ≠ u)
    (tp : G.Adj t p) (tu : G.Adj t u) :
    f G B {c} + f G B {t} ≥ alpha G B + 1 := by
  obtain ⟨_, _, _, _, forced⟩ := omissible_leaf_core conn leaf om
  -- A maximum beyond t avoids both contacts, so their pair is a proper cut.
  have proper : ({p, u} : Finset V) ≠ B \ {c, t} := by
    intro cover
    obtain ⟨I, hi, _, away⟩ := compulsory_contacts forced
    have del : (B \ {c}) \ {t} = B \ {c, t} := by ext; grind
    rw [del] at hi
    have single : Independent G (B \ {c, t}) {p} := by simp [Independent, hp]
    have lower := single.card_le_alpha
    rw [Finset.card_singleton, ← hi.2] at lower
    obtain ⟨v, hv⟩ := Finset.card_pos.mp lower
    have mem := hi.1.1 hv
    have := away p tp
    have := away u tu
    grind
  obtain ⟨w, hw, q, hq, out, adj⟩ := cd.2 {p, u} (by grind) (by simp) proper
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact contact_openings conn ih leaf cd hu hp hq ne.symm (by grind) tu tp adj
  · obtain rfl := Finset.mem_singleton.mp hw
    exact contact_openings conn ih leaf cd hp hu hq ne (by grind) tp tu adj

end FoolsSolitaire
