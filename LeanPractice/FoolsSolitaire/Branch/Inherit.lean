module

public import LeanPractice.FoolsSolitaire.Branch.Restrict
public import LeanPractice.FoolsSolitaire.Branch.Tools

/-! # Inheriting a return or an edge bonus beyond a leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B : Finset V} {c t p q : V} {k : ℕ}

private theorem keep_leaf_peg (G : SimpleGraph V) (c : V) :
    Earn G {c} ∅ 2 := by
  refine ⟨∅, .refl (Finset.empty_subset _), ?_, by simp [pegs]⟩
  refine ⟨Finset.sdiff_subset, ?_⟩
  intro u hu v hv e
  simp [pegs] at hu hv
  exact e.ne (hu.trans hv.symm)

theorem branch_inherit_return (conn : Connected G B) (_below : Below G B)
    (bound : LeafBound G B) (leaf : LeafAt G B c t) (om : Omissible G B c)
    (_cd : Connected G (B \ {c, t})) (_hp : p ∈ B \ {c, t}) (_tp : G.Adj t p)
    (ret : Return G (B \ {c, t}) t p k) (score : 2 * k ≥ alpha G (B \ {c, t})) :
    f G B {c} + f G B {t} ≥ alpha G B + 1 := by
  obtain ⟨_, sep, _, eq⟩ := leaf_layout conn leaf
  obtain ⟨hc, ht, ct⟩ := leaf.1
  have batch := earn_batch (return_keep ret) (keep_leaf_peg G c) sep
    (by simp [ct.ne.symm])
  have board : insert t ({c} ∪ (B \ {c, t})) = B := by ext; grind
  rw [board, show insert t (∅ : Finset V) = {t} by ext; simp] at batch
  have ft : 1 + k ≤ f G B {t} := by
    have := earn_after_full (.refl (Finset.singleton_subset_iff.mpr ht)) batch
    omega
  have fc := bound c t leaf
  rw [om.alpha_sdiff] at fc
  omega

theorem branch_inherit_bonus (conn : Connected G B) (_below : Below G B)
    (_bound : LeafBound G B) (leaf : LeafAt G B c t) (_om : Omissible G B c)
    (cd : Connected G (B \ {c, t})) (hp : p ∈ B \ {c, t}) (tp : G.Adj t p)
    (hq : q ∈ B \ {c, t}) (pq : G.Adj p q)
    (bonus : f G (B \ {c, t}) {p} + f G (B \ {c, t}) {q} ≥
      alpha G (B \ {c, t}) + 1) :
    f G B {c} + f G B {t} ≥ alpha G B + 1 := by
  obtain ⟨_, sep, _, eq⟩ := leaf_layout conn leaf
  obtain ⟨hc, ht, ct⟩ := leaf.1
  have hpB := (Finset.mem_sdiff.mp hp).1
  have hqB := (Finset.mem_sdiff.mp hq).1
  have ne := ct.ne
  have ptc : Step G B {c} {p, t} :=
    opening_step tp.symm ct.symm hpB ht (by grind) (by grind) (by grind)
      (by simp) (by simp [jump])
  have left := earn_apart (keep_leaf_peg G c)
    (earn_opt cd (Finset.singleton_subset_iff.mpr hp) (.inl (by simp))) sep
  have fc := earn_after ptc.reach (by grind) (by grind) (by grind) left
  have qpt : Step G B {t} {q, p} :=
    opening_step pq.symm tp.symm hqB hpB (by grind) (by grind) (by grind)
      (by simp) (by simp [jump])
  have ctp : Step G B {q, p} {c, t, q} :=
    opening_step ct tp hc ht qpt.wellFormed.2 (by grind) (by grind)
      (by simp) (by have := pq.ne; ext; simp [jump]; grind)
  have right := earn_opt cd (Finset.singleton_subset_iff.mpr hq) (.inl (by simp))
  have ft := earn_after (qpt.reach.tail ctp) Finset.sdiff_subset (by grind) (by grind) right
  omega

end FoolsSolitaire
