module

public import LeanPractice.FoolsSolitaire.Endgame.MarkedBase

/-! # Exiting a shared local play while retaining the peg at x in both games -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B J : Finset V} {x y c u : V}

theorem marked_exit_plays (h : TwoSides G S x y {y} B c)
    (hu : u ∈ B \ {c}) (uc : G.Adj u c)
    (play : Reach G (B \ {c}) {u} J) (free : u ∉ J) :
    Reach G S {x} ({c, y} ∪ insert u J) ∧ Reach G S {x, y} ({c, y} ∪ J) := by
  obtain ⟨board, _, _, sep, _⟩ := marked_base h
  obtain ⟨_, _, _, _, _, root, _⟩ := two_sides_layout h
  have xb := root.1
  have yb := Finset.disjoint_left.mp sep.1 (Finset.mem_singleton_self y)
  have xy := h.xy.ne
  have cb := h.cb
  have us : u ∈ S := by grind
  have cs : c ∈ S := by grind
  have sub : B \ {c} ⊆ S := by grind
  have js : J ⊆ B \ {c} := play.wellFormed.2
  have lift {H F : Finset V} (pre : Reach G S H (insert u F))
      (outside : ∀ v ∈ F, v ∉ B \ {c}) : Reach G S H (F ∪ J) := by
    have localStart : insert u F ∩ (B \ {c}) = {u} := by grind
    rw [← localStart] at play
    have full := pre.trans (play.lift sub pre.wellFormed.2)
    rwa [show insert u F \ (B \ {c}) = F by grind] at full
  have first : Reach G S {x} {u, c} :=
    (.refl (by unfold WellFormed; grind) : Reach G S {x} {x}).tail
      (opening_step uc h.xc.symm us cs (by grind) (by grind) (by grind)
        (by grind) (by unfold jump; grind))
  have left : Reach G S {x} {u, x, y} :=
    first.tail (opening_step h.xy.symm h.xc h.ctx.bad.hy h.ctx.bad.hx
      first.wellFormed.2 (by grind) (by grind) (by grind) (by unfold jump; grind))
  have right : Reach G S {x, y} {u, c, y} :=
    (.refl (by unfold WellFormed; grind) : Reach G S {x, y} {x, y}).tail
      (opening_step uc h.xc.symm us cs (by grind) (by grind) (by grind)
        (by grind) (by unfold jump; grind))
  have beforeExit := lift left (by grind)
  exact ⟨beforeExit.tail (opening_step uc h.xc.symm us cs beforeExit.wellFormed.2
    (by grind) (by grind) (by grind) (by unfold jump; grind)), lift right (by grind)⟩

theorem marked_exit_frame (h : TwoSides G S x y {y} B c)
    (hu : u ∈ B \ {c}) (uc : G.Adj u c)
    (count : alpha G B = 1 + alpha G (B \ {c}))
    (play : Reach G (B \ {c}) {u} J) (free : u ∉ J)
    (cover : Covers G (B \ {c}) (insert u J) J) : False := by
  obtain ⟨left, right⟩ := marked_exit_plays h hu uc play free
  obtain ⟨board, total, _, sep, _, _, leaf, _⟩ := marked_base h
  obtain ⟨_, _, _, _, _, root, _⟩ := two_sides_layout h
  have xb := root.1
  have yb := Finset.disjoint_left.mp sep.1 (Finset.mem_singleton_self y)
  have xy := h.xy.ne
  have xc := h.xc.ne
  have apart : Apart G {x} (B \ {c}) := by
    refine ⟨Finset.disjoint_left.mpr (by grind), ?_⟩
    intro a ha v hv adj
    obtain rfl := Finset.mem_singleton.mp ha
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mpr
      (leaf.2 v (by grind) adj))
  have ind : Independent G {x} (pegs {x} ∅) := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro a ha b hb e
    simp [pegs] at ha hb
    exact e.ne (ha.trans hb.symm)
  have keep : Earn G {x} ∅ 2 := by
    simpa [pegs] using earn_fixed (Finset.empty_subset _) ind
  have finish {H K : Finset V} {k : ℕ} (pre : Reach G S H ({c, y} ∪ K))
      (ks : K ⊆ B \ {c}) (gain : Earn G (B \ {c}) K k) :
      k + 2 ≤ 2 * f G S H := by
    rw [Nat.add_comm]
    exact earn_after pre (by grind) (by grind) (by grind) (earn_apart keep gain apart)
  obtain ⟨m, n, a, b, bound⟩ := cover
  have js : J ⊆ B \ {c} := play.wellFormed.2
  have one := finish left (by grind) a
  have two := finish right js b
  exact h.ctx.bad.fail ⟨h.ctx.bad.hx, h.ctx.bad.hy, xy, by omega⟩

end FoolsSolitaire
