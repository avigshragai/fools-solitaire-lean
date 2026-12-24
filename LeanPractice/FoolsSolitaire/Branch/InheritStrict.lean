module

public import LeanPractice.FoolsSolitaire.Branch.Restrict
public import LeanPractice.FoolsSolitaire.Branch.Tools

/-! # Inheriting the two-contact alternative through a unique contact -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B S H J K : Finset V} {c t x p i r q : V}

private theorem keep_one (conn : Connected G J) (sub : J ⊆ S)
    (valid : H ⊆ S) (start : H ∩ J = K) (holes : K.Nonempty)
    (outside : (S \ J) \ H = {t}) (sep : ∀ v ∈ J, ¬ G.Adj t v) :
    Earn G S H (2 * (1 + f G J K)) := by
  subst K
  obtain ⟨L, play, ind, count⟩ := earn_opt conn Finset.inter_subset_right (.inl holes)
  have ht : t ∈ (S \ J) \ H := by rw [outside]; simp
  have out := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2
  have inside : L ⊆ J := play.wellFormed.2
  have eq : pegs S ((H \ J) ∪ L) = insert t (pegs J L) := by
    unfold pegs
    ext v
    have := Finset.ext_iff.mp outside v
    grind
  refine ⟨_, play.lift sub valid, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
  · rw [eq]
    intro u hu v hv e
    rcases Finset.mem_insert.mp hu with rfl | hu <;>
      rcases Finset.mem_insert.mp hv with h | hv
    · exact e.ne h.symm
    · exact sep v (ind.1 hv) e
    · subst v
      exact sep u (ind.1 hu) e.symm
    · exact ind.2 u hu v hv e
  · rw [eq, Finset.card_insert_of_notMem (fun h => out (ind.1 h))]
    omega

private theorem strict_openings (leaf : LeafAt G B c t) (hx : x ∉ B) (xc : G.Adj x c)
    (hp : p ∈ B \ {c, t}) (tp : G.Adj t p)
    (hi : i ∈ (B \ {c, t}) \ {p}) (hr : r ∈ (B \ {c, t}) \ {p})
    (hq : q ∈ (B \ {c, t}) \ {p}) (ir : i ≠ r) (iq : i ≠ q)
    (pi : G.Adj p i) (pr : G.Adj p r) (rq : G.Adj r q) :
    Reach G B {t} {t, p, r, q} ∧
    Reach G (insert x B) {x} {x, c, p, r, q, i} := by
  obtain ⟨hc, ht, ct⟩ := leaf.1
  have ne := ct.ne
  have nr := rq.ne
  constructor
  · have a : Step G B {t} {i, p} :=
      opening_step pi.symm tp.symm (by grind) (by grind) (by grind)
        (by grind) (by grind) (by simp) (by simp [jump])
    have b : Step G B {i, p} {q, r, i} :=
      opening_step rq.symm pr.symm (by grind) (by grind) a.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
    have d : Step G B {q, r, i} {t, p, r, q} :=
      opening_step tp pi ht (by grind) b.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
    exact (a.reach.tail b).tail d
  · have a : Step G (insert x B) {x} {t, c} :=
      opening_step ct.symm xc.symm (by grind) (by grind) (by grind)
        (by grind) (by grind) (by simp) (by simp [jump])
    have b : Step G (insert x B) {t, c} {i, p, c} :=
      opening_step pi.symm tp.symm (by grind) (by grind) a.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
    have d : Step G (insert x B) {i, p, c} {q, r, i, c} :=
      opening_step rq.symm pr.symm (by grind) (by grind) b.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
    have e : Step G (insert x B) {q, r, i, c} {p, t, q, r, i} :=
      opening_step tp.symm ct.symm (by grind) (by grind) d.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
    have f : Step G (insert x B) {p, t, q, r, i} {x, c, p, r, q, i} :=
      opening_step xc ct (by simp) (by grind) e.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind)
    exact (((a.reach.tail b).tail d).tail e).tail f

theorem branch_inherit_strict (conn : Connected G B) (below : Below G B)
    (bound : LeafBound G B) (leaf : LeafAt G B c t) (om : Omissible G B c)
    (hx : x ∉ B) (xc : G.Adj x c) (_cd : Connected G (B \ {c, t}))
    (hp : p ∈ B \ {c, t}) (tp : G.Adj t p)
    (unique : ∀ v ∈ B \ {c, t}, G.Adj t v → v = p)
    (op : Omissible G (B \ {c, t}) p) (cj : Connected G ((B \ {c, t}) \ {p}))
    (hi : i ∈ (B \ {c, t}) \ {p}) (hr : r ∈ (B \ {c, t}) \ {p})
    (hq : q ∈ (B \ {c, t}) \ {p}) (ir : i ≠ r) (iq : i ≠ q) (rqne : r ≠ q)
    (pi : G.Adj p i) (pr : G.Adj p r) (rq : G.Adj r q) : BranchCase G B c x := by
  obtain ⟨hc, ht, ct⟩ := leaf.1
  have ne := ct.ne
  have sub : (B \ {c, t}) \ {p} ⊆ B := Finset.sdiff_subset.trans Finset.sdiff_subset
  have nested := (below_piece below cj sub hc (by simp)
    (Finset.one_lt_card.mpr ⟨r, hr, q, hq, rqne⟩)).2.2.1
  obtain ⟨_, _, _, _, _, _, scores⟩ := nested r hr q hq i hi rqne ir.symm iq.symm
  obtain ⟨first, second⟩ := strict_openings leaf hx xc hp tp hi hr hq ir iq pi pr rq
  have left := keep_one (t := c) (K := {r, q}) cj sub first.wellFormed.2
    (by grind) (by simp) (by grind) (by
      intro v hv e
      exact (show v ≠ t by grind) (leaf.2 v (sub hv) e))
  have ft := earn_after_full first left
  have right := keep_one (S := B \ {c}) (t := t) (K := {r, q, i})
    (H := {x, c, p, r, q, i} ∩ (B \ {c})) cj (by grind) Finset.inter_subset_right
    (by grind) (by simp) (by grind) (by
      intro v hv e
      exact (show v ≠ p by grind) (unique v (Finset.mem_sdiff.mp hv).1 e))
  obtain ⟨k, ret, count⟩ := return_after hx hc second (by simp) (by simp) right
  by_cases enough : 2 * k ≥ alpha G B
  · exact Or.inl ⟨k, ret, enough⟩
  have eq := (omissible_leaf_core conn leaf om).2.2.1
  rw [op.alpha_sdiff] at scores
  have strict : 2 * f G B {t} > alpha G B := by omega
  have fc := bound c t leaf
  rw [om.alpha_sdiff] at fc
  exact Or.inr (Or.inl ⟨t, ht, ct, by omega⟩)

end FoolsSolitaire
