module

public import LeanPractice.FoolsSolitaire.Nested.BothGeometry

/-! # Both orientations with no edge between the roots and no large middle branch -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B E C X Z T : Finset V} {s t y u v c r : V}

private theorem fixed_pegs (ind : Independent G T T) : Earn G T ∅ (2 * T.card) := by
  simpa [pegs] using earn_fixed (G := G) (D := T) (H := ∅)
    (Finset.empty_subset _) (by simpa [pegs] using ind)

-- The two scores on the root-deleted side both include every leaf.
private theorem side_scores (h : BadQ G S s t y) (l : Wing G S s t y A B) :
    ∃ u v U W, s ∈ S \ A ∧ u ∈ (S \ A) \ {s} ∧ v ∈ (S \ A) \ {s} ∧
      G.Adj s u ∧ G.Adj u v ∧ R G (S \ A) s ∧ P G (S \ A) s u ∧ P G (S \ A) s v ∧
      Earn G ((S \ A) \ {s}) {u} (2 * U) ∧ Earn G ((S \ A) \ {s}) {u,v} (2 * W) ∧
      alpha G ((S \ A) \ {s}) ≤ U + W := by
  obtain ⟨conn, _, _, _, L, u, v, split, ind, sep, out, cb, su, ⟨ub, vb, uv⟩, _⟩ :=
    wing_side h l
  have ss : s ∈ S \ A := by rw [split]; simp
  have bs : B ⊆ S \ A := by rw [split]; grind
  have us := bs ub
  have vs := bs vb
  have sv : s ≠ v := by grind
  have small := below_piece h.below conn Finset.sdiff_subset h.hy
    (by simp [l.hy]) (Finset.one_lt_card.mpr ⟨s, ss, u, us, su.ne⟩)
  have pair := (below_piece h.below cb (bs.trans Finset.sdiff_subset) h.hs
    (by grind) (Finset.one_lt_card.mpr ⟨u, ub, v, vb, uv.ne⟩)).1
  refine ⟨u, v, f G B {u} + L.card, f G B {u,v} + L.card, ss, by grind, by grind,
    su, uv, small.2.1.1 s ss, small.1 s ss u us su.ne, small.1 s ss v vs sv, ?_⟩
  rw [show (S \ A) \ {s} = B ∪ L by grind]
  have play (J : Finset V) (sub : J ⊆ B) (ne : J.Nonempty) :
      Earn G (B ∪ L) J (2 * (f G B J + L.card)) := by
    simpa [Nat.mul_add] using earn_apart (earn_opt cb sub (.inl ne)) (fixed_pegs ind) sep
  refine ⟨play _ (by grind) (by simp), play _ (by grind) (by simp), ?_⟩
  rw [alpha_apart sep]
  have ab := (pair u ub v vb uv.ne).2.2.2
  have al : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  omega

private theorem separation (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (w : Wing G S t s y E C) (no : ¬ G.Adj s t) :
    Apart G (S \ A) (S \ E) ∧
    Apart G (((S \ A) \ {s}) ∪ ((S \ E) \ {t})) (A ∩ E) ∧
    Apart G ((S \ A) ∪ (S \ E)) ((A ∩ E) \ {y}) := by
  obtain ⟨_, d, a, b, _, _, _, _, _, _, cross, left, right⟩ := both_layout h l w
  refine ⟨⟨d, ?_⟩, apart_union_left.mpr ⟨⟨a.mono_left Finset.sdiff_subset, ?_⟩,
    ⟨b.mono_left Finset.sdiff_subset, ?_⟩⟩, apart_union_left.mpr
    ⟨⟨a.mono_right Finset.sdiff_subset, ?_⟩, ⟨b.mono_right Finset.sdiff_subset, ?_⟩⟩⟩
  · intro i hi j hj e
    obtain ⟨rfl,rfl⟩ := cross i hi j hj e
    exact no e
  · intro i hi j hj e
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr
      (left i (Finset.mem_sdiff.mp hi).1 j hj e).1)
  · intro i hi j hj e
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr
      (right i (Finset.mem_sdiff.mp hi).1 j hj e).1)
  · intro i hi j hj e
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr
      (left i hi j (Finset.mem_sdiff.mp hj).1 e).2)
  · intro i hi j hj e
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr
      (right i hi j (Finset.mem_sdiff.mp hj).1 e).2)


private theorem move_small {H J : Finset V} {a b d : V}
    (ab : G.Adj a b) (bd : G.Adj b d) (ha : a ∈ S) (hb : b ∈ S)
    (valid : H ⊆ S) (free : a ∉ H) (mid : b ∉ H) (hole : d ∈ H)
    (eq : jump H a b d = J) : Step G S H J :=
  ⟨a,b,d,⟨valid,ha,hb,valid hole,ab.ne,by grind,bd.ne,ab,bd,free,mid,hole⟩,eq.symm⟩

private theorem singleton_row (board : S = X ∪ Z ∪ {y}) (sep : Apart G X Z)
    (middle : Apart G ((X \ {s}) ∪ (Z \ {t})) {y})
    (sx : s ∈ X) (tz : t ∈ Z) (yx : y ∉ X) (yz : y ∉ Z)
    (ux : u ∈ X \ {s}) (vx : v ∈ X \ {s}) (cz : c ∈ Z \ {t})
    (su : G.Adj s u) (uv : G.Adj u v) (tc : G.Adj t c)
    (sy : G.Adj s y) (ty : G.Adj t y) {W U : ℕ}
    (ew : Earn G (X \ {s}) {u,v} (2 * W)) (eu : Earn G (Z \ {t}) {c} (2 * U)) :
    W + U + 1 ≤ f G S {s,t} := by
  have dis := Finset.disjoint_left.mp sep.1
  have ne := uv.ne
  have a : Step G S {s,t} {u,v,t} := by
    apply move_small uv.symm su.symm <;> grind [jump]
  have b : Step G S {u,v,t} {u,v,s,y} := by
    apply move_small sy ty.symm <;> grind [jump]
  have d : Step G S {u,v,s,y} {u,v,s,t,c} := by
    apply move_small tc.symm ty <;> grind [jump]
  have iy : Independent G {y} {y} := by
    refine ⟨Finset.Subset.refl _, ?_⟩
    simp
  have sides := earn_apart ew eu (apart_subset_left
    (apart_subset_right sep Finset.sdiff_subset) Finset.sdiff_subset)
  have all := earn_apart sides (fixed_pegs iy) middle
  rw [Finset.card_singleton] at all
  have score := earn_after ((a.reach.tail b).tail d) (by grind) (by grind) (by grind) all
  omega

theorem both_singleton (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (w : Wing G S t s y E C) (no : ¬ G.Adj s t) (one : A ∩ E = {y}) : False := by
  obtain ⟨board, _, _, _, cx, cz, _, _, sy, ty, _⟩ := both_layout h l w
  obtain ⟨sep, mid, _⟩ := separation h l w no
  rw [one] at board mid
  obtain ⟨u,v,U,W,sx,ux,vx,su,uv,rs,_,_,eu,ew,ab⟩ := side_scores h l
  obtain ⟨c,d,F,D,tz,cz',dz,tc,cd,rt,_,_,ef,ed,ac⟩ := side_scores (badQ_swap h) w
  have yx : y ∉ S \ A := by simp [l.hy]
  have yz : y ∉ S \ E := by simp [w.hy]
  have first := singleton_row board sep mid sx tz yx yz ux vx cz' su uv tc sy ty ew ef
  have second := singleton_row (S := S) (X := S \ E) (Z := S \ A) (y := y)
    (by rw [Finset.union_comm (S \ E)]; exact board) (apart_symm sep)
    (s := t) (t := s) (by rw [Finset.union_comm]; exact mid)
    tz sx yz yx cz' dz ux tc cd su ty sy ed eu
  rw [Finset.pair_comm t s] at second
  have sides := earn_apart (earn_opt cx (Finset.singleton_subset_iff.mpr sx)
    (.inl (Finset.singleton_nonempty _))) (earn_opt cz (Finset.singleton_subset_iff.mpr tz)
    (.inl (Finset.singleton_nonempty _))) sep
  have start : Reach G S {s,t,y} {s,t,y} := .refl (by unfold WellFormed; grind)
  have score := earn_after start (by grind) (by grind) (by grind) sides
  have left := (alpha_mono G (show (S \ A) \ {s} ⊆ S \ A from Finset.sdiff_subset)).trans rs.2
  have right := (alpha_mono G (show (S \ E) \ {t} ⊆ S \ E from Finset.sdiff_subset)).trans rt.2
  have total := both_alpha h l w
  rw [one] at total
  have ay : alpha G {y} ≤ 1 := alpha_le fun _ hi =>
    (Finset.card_le_card hi.1).trans (by simp)
  apply h.fail
  refine ⟨h.hs,h.ht,h.hy,h.hst,h.hsy,h.hty,?_⟩
  omega


private theorem isolated_row (h : BadQ G S s t y) (board : S \ {y} = X ∪ Z ∪ T)
    (sep : Apart G X Z) (mid : Apart G (X ∪ Z) T) (ind : Independent G T T)
    (cx : Connected G X) (cz : Connected G Z)
    (px : P G X s v) (pz : P G Z t c) (ux : u ∈ X \ {s}) (hr : r ∈ T)
    (su : G.Adj s u) (uv : G.Adj u v) (tc : G.Adj t c)
    (sy : G.Adj s y) (ty : G.Adj t y) (yr : G.Adj y r) : False := by
  obtain ⟨sx,vx,sv,bx⟩ := px
  obtain ⟨tz,cz',nt,bz⟩ := pz
  have dis := Finset.disjoint_left.mp sep.1
  have away := Finset.disjoint_left.mp mid.1
  have hy := h.hy
  have inside (i : V) (hi : i ∈ X ∪ Z ∪ T) : i ∈ S ∧ i ≠ y := by
    rw [← board] at hi
    simpa using hi
  have hs := inside s (by grind)
  have ht := inside t (by grind)
  have hu := inside u (by grind)
  have hv := inside v (by grind)
  have hc := inside c (by grind)
  have hr' := inside r (by grind)
  have rx : r ∉ X := fun a => away (Finset.mem_union_left _ a) hr
  have rz : r ∉ Z := fun a => away (Finset.mem_union_right _ a) hr
  have ne := uv.ne
  have a : Step G S {s,t} {u,v,t} := by
    apply move_small uv.symm su.symm <;> grind [jump]
  have b : Step G S {u,v,t} {u,v,r,y} := by
    apply move_small yr.symm ty.symm <;> grind [jump]
  have d : Step G S {u,v,r,y} {u,v,r,c,t} := by
    apply move_small tc.symm ty <;> grind [jump]
  have e : Step G S {u,v,r,c,t} {s,v,t,c,y,r} := by
    have uc : u ≠ c := by grind
    have ut : u ≠ t := by grind
    have ur : u ≠ r := by grind
    refine move_small sy.symm su hy hs.1 (by grind) (by grind) (by grind) (by simp) ?_
    ext i
    simp [jump]
    grind
  have keep := earn_fixed (G := G) (D := T) (H := {r})
    (Finset.singleton_subset_iff.mpr hr) (by
      refine ⟨Finset.sdiff_subset, fun i hi j hj =>
        ind.2 i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1⟩)
  rw [pegs, Finset.sdiff_singleton_eq_erase] at keep
  have first := earn_apart (earn_apart
    (earn_opt (H := {s,v}) cx (by unfold WellFormed; grind) (.inl (by simp)))
    (earn_opt (H := {t,c}) cz (by unfold WellFormed; grind) (.inl (by simp))) sep) keep mid
  have scoreI := earn_after (((a.reach.tail b).tail d).tail e)
    (by grind) (by grind) (by grind) first
  have second := earn_apart (earn_apart
    (earn_opt cx (Finset.singleton_subset_iff.mpr sx) (.inl (Finset.singleton_nonempty _)))
    (earn_opt cz (Finset.singleton_subset_iff.mpr tz) (.inl (Finset.singleton_nonempty _)))
    sep) (fixed_pegs ind) mid
  have start : Reach G S {s,t,y} {s,t,y} := .refl (by unfold WellFormed; grind)
  have scoreII := earn_after start (by grind) (by grind) (by grind) second
  have total := alpha_delete_one G S y
  rw [board, alpha_apart mid, alpha_apart sep] at total
  have bound : alpha G T ≤ T.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  have count := Finset.card_erase_add_one hr
  apply h.fail
  refine ⟨h.hs,h.ht,h.hy,h.hst,h.hsy,h.hty,?_⟩
  omega

theorem both_isolated (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (w : Wing G S t s y E C) (no : ¬ G.Adj s t)
    (k : (largeParts G ((A ∩ E) \ {y})).card = 0) : False := by
  by_cases one : A ∩ E = {y}
  · exact both_singleton h l w no one
  obtain ⟨board, _, _, _, cx, cz, cy, hy, sy, ty, _⟩ := both_layout h l w
  obtain ⟨sep, _, mid⟩ := separation h l w no
  obtain ⟨ind, _, touch⟩ := large_zero k
  have root : RootedAt G y ((A ∩ E) \ {y}) :=
    ⟨by simp, by rwa [show insert y ((A ∩ E) \ {y}) = A ∩ E by grind]⟩
  have ne : ((A ∩ E) \ {y}).Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty] at empty
    grind
  obtain ⟨r, hr⟩ := ne
  obtain ⟨u,v,_,_,_,ux,_,su,uv,_,_,px,_⟩ := side_scores h l
  obtain ⟨c,_,_,_,_,_,_,tc,_,_,pz,_⟩ := side_scores (badQ_swap h) w
  exact isolated_row h (by grind) sep mid ind cx cz px pz ux hr su uv tc sy ty (touch y root r hr)

end FoolsSolitaire
