module

public import LeanPractice.FoolsSolitaire.Nested.Setup

/-! # Contact openings for the nested bound, §4.2 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L H : Finset V} {p q y u v z w : V}

section

variable (h : BadQ G S p q y) (ha : A ∈ parts G (S \ {p}))
  (split : off S p A = B ∪ L) (cb : Connected G B)
  (ind : Independent G L L) (sep : Apart G B L)

include h ha split cb ind sep

-- Freeze the vacant pivot. The whole of L plays from the empty hole set by reflexivity.
private theorem contact_finish {J K : Finset V}
    (ja : J ⊆ A) (kb : K ⊆ B) (nj : J.Nonempty) (nk : K.Nonempty)
    (play : Reach G S H (insert p (J ∪ K))) :
    f G A J + f G B K + L.card ≤ f G S H := by
  obtain ⟨board, apart, pa, pd⟩ := rooted_split h.conn h.hs ha
  rw [split] at board apart pd
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have right := earn_apart (earn_opt cb kb (.inl nk)) fixed sep
  rw [Finset.union_empty] at right
  have both := earn_apart (earn_opt (mem_parts_iff.mp ha).1 ja (.inl nj)) right apart
  have out := pa.1
  have outside := pd.1
  have score := earn_after play (by grind) (by grind) (by grind) both
  omega

variable (pu : G.Adj p u) (za : z ∈ A) (pz : G.Adj p z)
include pu za pz

private theorem contact_v_game (uv : Edge G B u v) (sub : H ⊆ A) (free : z ∉ H) :
    f G A (insert z H) + f G B {v} + L.card ≤ f G S (insert p H) := by
  obtain ⟨board, apart, pa, pd⟩ := rooted_split h.conn h.hs ha
  rw [split] at board apart pd
  have d := Finset.disjoint_left.mp apart.1
  have out := pd.1
  obtain ⟨ub, vb, adj⟩ := uv
  have play : Reach G S (insert p H) (insert z (insert v (insert p H))) := by
    refine twoBranchOpening (p := p) (uA := u) (by unfold WellFormed; grind) (by simp)
      ⟨h.hs, ?_, pu⟩ ⟨?_, ?_, adj⟩ ⟨h.hs, ?_, pz⟩ ?_ ?_ ?_ ?_ ?_
    all_goals grind
  apply contact_finish h ha split cb ind sep (Finset.insert_subset za sub)
    (Finset.singleton_subset_iff.mpr vb) (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)
  convert play using 1
  grind

private theorem contact_u_game (ub : u ∈ B) (wa : w ∈ A) (zw : G.Adj z w)
    (sub : H ⊆ A) (free : z ∉ H) (fw : w ∉ H) :
    f G A (insert w H) + f G B {u} + L.card ≤ f G S (insert p H) := by
  obtain ⟨board, apart, pa, pd⟩ := rooted_split h.conn h.hs ha
  rw [split] at board apart pd
  have d := Finset.disjoint_left.mp apart.1
  have out := pd.1
  have outside := pa.1
  have play : Reach G S (insert p H) (insert u (insert w (insert p H))) := by
    refine twoBranchOpening (p := p) (uA := z) (by unfold WellFormed; grind) (by simp)
      ⟨h.hs, ?_, pz⟩ ⟨?_, ?_, zw⟩ ⟨h.hs, ?_, pu⟩ ?_ ?_ ?_ ?_ ?_
    all_goals grind
  apply contact_finish h ha split cb ind sep (Finset.insert_subset wa sub)
    (Finset.singleton_subset_iff.mpr ub) (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)
  convert play using 1
  grind

private theorem contact_w_game (uv : Edge G B u v) (zq : G.Adj z q)
    (sub : H ⊆ A) (free : z ∉ H) (hole : q ∈ H) :
    f G A (insert z (H.erase q)) + f G B {u,v} + L.card ≤ f G S (insert p H) := by
  obtain ⟨board, apart, pa, pd⟩ := rooted_split h.conn h.hs ha
  rw [split] at board apart pd
  have d := Finset.disjoint_left.mp apart.1
  have out := pd.1
  have outside := pa.1
  obtain ⟨ub, vb, adj⟩ := uv
  have first : Legal G S (insert p H) v u p := by
    refine ⟨?_, ?_, ?_, h.hs, adj.ne.symm, ?_, pu.ne.symm, adj.symm, pu.symm, ?_, ?_, by simp⟩
    all_goals grind [WellFormed]
  have second : Legal G S (jump (insert p H) v u p) p z q := by
    refine ⟨first.wellFormed_jump, h.hs, ?_, h.ht, pz.ne, h.hst, zq.ne, pz, zq, ?_, ?_, ?_⟩
    all_goals grind [jump]
  apply contact_finish h ha split cb ind sep
    (Finset.insert_subset za ((Finset.erase_subset _ _).trans sub))
    (Finset.insert_subset ub (Finset.singleton_subset_iff.mpr vb))
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
  convert first.step.reach.tail second.step using 1
  grind [jump]

end

theorem nested_contact_v (h : BadQ G S p q y) (ha : A ∈ parts G (S \ {p}))
    (qa : q ∈ A) (ya : y ∈ A) (split : off S p A = B ∪ L)
    (cb : Connected G B) (ind : Independent G L L) (sep : Apart G B L)
    (pu : G.Adj p u) (uv : Edge G B u v) (za : z ∈ A)
    (zq : z ≠ q) (zy : z ≠ y) (pz : G.Adj p z) :
    f G A {q,z} + f G A {q,z,y} + 2 * f G B {v} + 2 * L.card ≤
      f G S {p,q} + f G S {p,q,y} := by
  have one := contact_v_game (H := {q}) h ha split cb ind sep pu za pz uv
    (by grind) (by grind)
  have two := contact_v_game (H := {q,y}) h ha split cb ind sep pu za pz uv
    (by grind) (by grind)
  rw [show ({z,q} : Finset V) = {q,z} by grind] at one
  rw [show ({z,q,y} : Finset V) = {q,z,y} by grind] at two
  omega

theorem nested_contact_u (h : BadQ G S p q y) (ha : A ∈ parts G (S \ {p}))
    (qa : q ∈ A) (ya : y ∈ A) (split : off S p A = B ∪ L)
    (cb : Connected G B) (ind : Independent G L L) (sep : Apart G B L)
    (pu : G.Adj p u) (uv : Edge G B u v) (za : z ∈ A)
    (zq : z ≠ q) (zy : z ≠ y) (pz : G.Adj p z)
    (wa : w ∈ A) (wq : w ≠ q) (wy : w ≠ y) (zw : G.Adj z w) :
    f G A {q,w} + f G A {q,w,y} + 2 * f G B {u} + 2 * L.card ≤
      f G S {p,q} + f G S {p,q,y} := by
  have one := contact_u_game (H := {q}) h ha split cb ind sep pu za pz uv.1 wa zw
    (by grind) (by grind) (by grind)
  have two := contact_u_game (H := {q,y}) h ha split cb ind sep pu za pz uv.1 wa zw
    (by grind) (by grind) (by grind)
  rw [show ({w,q} : Finset V) = {q,w} by grind] at one
  rw [show ({w,q,y} : Finset V) = {q,w,y} by grind] at two
  omega

theorem nested_contact_w (h : BadQ G S p q y) (ha : A ∈ parts G (S \ {p}))
    (qa : q ∈ A) (ya : y ∈ A) (split : off S p A = B ∪ L)
    (cb : Connected G B) (ind : Independent G L L) (sep : Apart G B L)
    (pu : G.Adj p u) (uv : Edge G B u v) (za : z ∈ A)
    (zq : z ≠ q) (zy : z ≠ y) (pz : G.Adj p z) (adj : G.Adj z q) :
    f G A {z} + f G A {z,y} + 2 * f G B {u,v} + 2 * L.card ≤
      f G S {p,q} + f G S {p,q,y} := by
  have one := contact_w_game (H := {q}) h ha split cb ind sep pu za pz uv adj
    (by grind) (by grind) (by grind)
  have two := contact_w_game (H := {q,y}) h ha split cb ind sep pu za pz uv adj
    (by grind) (by grind) (by grind)
  have diff := h.hty
  rw [show insert z (({q} : Finset V).erase q) = {z} by grind] at one
  rw [show insert z (({q,y} : Finset V).erase q) = {z,y} by grind] at two
  omega

theorem nested_contact_y (h : BadQ G S p q y) (ha : A ∈ parts G (S \ {p}))
    (qa : q ∈ A) (ya : y ∈ A) (split : off S p A = B ∪ L)
    (cb : Connected G B) (ind : Independent G L L) (sep : Apart G B L)
    (pu : G.Adj p u) (uv : Edge G B u v) (za : z ∈ A)
    (zq : z ≠ q) (zy : z ≠ y) (pz : G.Adj p z) (adj : G.Adj z y) :
    f G A {q,y} + f G A {q,y,z} + f G B {u} + f G B {v} + 2 * L.card ≤
      f G S {p,q} + f G S {p,q,y} := by
  have one := contact_u_game (H := {q}) h ha split cb ind sep pu za pz uv.1 ya adj
    (by grind) (by grind) (by simp [h.hty.symm])
  have two := contact_v_game (H := {q,y}) h ha split cb ind sep pu za pz uv
    (by grind) (by grind)
  rw [show ({y,q} : Finset V) = {q,y} by grind] at one
  rw [show ({z,q,y} : Finset V) = {q,y,z} by grind] at two
  omega

end FoolsSolitaire
