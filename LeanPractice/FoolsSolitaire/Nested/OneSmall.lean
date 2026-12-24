module

public import LeanPractice.FoolsSolitaire.Nested.OneGeometry

/-! # A singleton y-component in the single orientation, §4.4 rows 1–2 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B X Y D C L : Finset V} {s t y u v c d : V}

private theorem small_step {H J : Finset V} {a b r : V}
    (ab : G.Adj a b) (br : G.Adj b r) (ha : a ∈ S) (hb : b ∈ S)
    (valid : H ⊆ S) (free : a ∉ H) (mid : b ∉ H) (hole : r ∈ H)
    (eq : jump H a b r = J) : Step G S H J :=
  ⟨a,b,r,⟨valid,ha,hb,valid hole,ab.ne,by grind,br.ne,ab,br,free,mid,hole⟩,eq.symm⟩

private theorem small_plays (board : S = insert t (X ∪ {y} ∪ D))
    (out : t ∉ X ∪ {y} ∪ D) (yx : y ∉ X) (yd : y ∉ D) (sep : Disjoint X D)
    (sx : s ∈ X) (ux : u ∈ X) (vx : v ∈ X) (sv : s ≠ v)
    (hc : c ∈ D) (hd : d ∈ D) (st : G.Adj s t) (ty : G.Adj t y)
    (su : G.Adj s u) (uv : G.Adj u v) (tc : G.Adj t c) (cd : G.Adj c d) :
    Reach G S {s,t} {s,t,y,d} ∧ Reach G S {s,t,y} {s,v,t,y,c,d} := by
  have dis := Finset.disjoint_left.mp sep
  have ns := su.ne
  have nu := uv.ne
  have nc := cd.ne
  have a : Step G S {s,t} {s,c,d} := by
    apply small_step cd.symm tc.symm <;> grind [jump]
  have b : Step G S {s,c,d} {s,t,y,d} := by
    apply small_step ty.symm tc <;> grind [jump]
  have e : Step G S {s,t,y} {v,u,t,y} := by
    apply small_step uv.symm su.symm <;> grind [jump]
  have f₁ : Step G S {v,u,t,y} {v,u,y,c,d} := by
    apply small_step cd.symm tc.symm <;> grind [jump]
  have g : Step G S {v,u,y,c,d} {s,v,t,y,c,d} := by
    apply small_step st.symm su <;> grind [jump]
  exact ⟨a.reach.tail b, (e.reach.tail f₁).tail g⟩

private theorem small_group (h : BadQ G S s t y) (board : S = insert t (X ∪ {y} ∪ D))
    (out : t ∉ X ∪ {y} ∪ D) (xy : Apart G X {y}) (xd : Apart G X D)
    (yd : Apart G {y} D) (root : RootedAt G t D) (count : (largeParts G D).card ≠ 1)
    (cx : Connected G X) (rs : R G X s) :
    alpha G X + alpha G D ≤ f G S {s,t} + f G S {s,t,y} := by
  have sx := rs.1
  have ex := earn_opt cx (Finset.singleton_subset_iff.mpr sx) (.inl (Finset.singleton_nonempty _))
  have iy : Independent G {y} {y} := by
    refine ⟨Finset.Subset.refl _, ?_⟩
    simp
  have ey : Earn G {y} ∅ 2 := by
    simpa [pegs] using earn_fixed (G := G) (D := {y}) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using iy)
  have first : Reach G S {s,t} {s,t} := .refl (by unfold WellFormed; grind)
  have second : Reach G S {s,t,y} {s,t,y} := .refl (by unfold WellFormed; grind)
  have one := rooted_batch_finish h.below root count (apart_union_left.mpr ⟨xd, yd⟩)
    (by grind) (earn_apart ex ey xy) first (by grind) (by grind) (by grind)
  have yx := Finset.disjoint_right.mp xy.1 (Finset.mem_singleton_self y)
  have yn := Finset.disjoint_left.mp yd.1 (Finset.mem_singleton_self y)
  have two := rooted_batch_finish h.below root count xd (by grind) ex second
    (by grind) (by grind) (by grind)
  have bound := rs.2
  omega

private theorem small_pair (h : BadQ G S s t y) (board : S = insert t (X ∪ {y} ∪ D))
    (out : t ∉ X ∪ {y} ∪ D) (yx : y ∉ X) (yd : y ∉ D) (xd : Apart G X D)
    (cx : Connected G X) (px : P G X s v) (ux : u ∈ X)
    (st : G.Adj s t) (ty : G.Adj t y) (su : G.Adj s u) (uv : G.Adj u v)
    (root : RootedAt G t D) (count : (largeParts G D).card = 1) :
    alpha G X + alpha G D ≤ f G S {s,t} + f G S {s,t,y} := by
  obtain ⟨C,L,c,d,big,tc,⟨cc,dc,cd⟩,_,split,cl,_,ind⟩ := large_one root count
  obtain ⟨part,size⟩ := mem_largeParts.mp big
  have sub := (part_split part).1
  have conn := (mem_parts_iff.mp part).1
  have ds : D ⊆ S := by grind
  have pair := (below_piece h.below conn (sub.trans ds) h.ht
    (fun ht => root.1 (sub ht)) size).1
  have bound := (letters_edge conn pair ⟨cc,dc,cd⟩).2.2
  obtain ⟨sx,vx,sv,bx⟩ := px
  obtain ⟨first,second⟩ := small_plays board out yx yd xd.1 sx ux vx sv
    (sub cc) (sub dc) st ty su uv tc cd
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  rw [split] at xd
  have finish {H J K T : Finset V} (play : Reach G S H T)
      (jx : J ⊆ X) (kc : K ⊆ C) (nj : J.Nonempty) (nk : K.Nonempty)
      (eq : T = insert t (insert y (J ∪ K))) :
      f G X J + f G C K + L.card ≤ f G S H := by
    have earn := earn_apart (earn_opt cx jx (.inl nj))
      (earn_apart (earn_opt conn kc (.inl nk)) fixed cl) xd
    have score := earn_after play (by grind) (by grind) (by grind) earn
    omega
  have one := finish first (Finset.singleton_subset_iff.mpr sx)
    (Finset.singleton_subset_iff.mpr dc) (by simp) (by simp) (by grind)
  have two := finish second (Finset.insert_subset sx (Finset.singleton_subset_iff.mpr vx))
    (Finset.insert_subset cc (Finset.singleton_subset_iff.mpr dc)) (by simp) (by simp) (by grind)
  have leaves : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  rw [split, alpha_apart cl]
  omega

theorem one_small (h : BadQ G S s t y) (w : Wing G S s t y A B)
    (rev : ¬ Good G S t s y) (py : Y ∈ parts G (S \ {t})) (yy : y ∈ Y)
    (single : Y = {y}) : False := by
  obtain ⟨st, _, _, layout⟩ := one_layout h w rev
  obtain ⟨board,out,xy,xd,yd,cx,_,_,root⟩ := layout Y py yy
  have om := one_y_omissible h py single
  subst Y
  obtain ⟨_,_,_,_,L,u,v,side,_,_,outside,_,su,⟨ub,vb,uv⟩,_⟩ := wing_side h w
  have sx : s ∈ S \ A := by rw [side]; simp
  have ux : u ∈ S \ A := by rw [side]; grind
  have vx : v ∈ S \ A := by rw [side]; grind
  have sv : s ≠ v := by grind
  have small := below_piece h.below cx Finset.sdiff_subset h.ht (by simp [w.ht])
    (Finset.one_lt_card.mpr ⟨s,sx,u,ux,su.ne⟩)
  let D := off S t (S \ A) \ {y}
  have score : alpha G (S \ A) + alpha G D ≤ f G S {s,t} + f G S {s,t,y} := by
    by_cases count : (largeParts G D).card = 1
    · obtain ⟨z,hz,r,hr,zr⟩ := part_contact h.conn
        (Finset.singleton_subset_iff.mpr h.ht) (Finset.singleton_nonempty t) py
      have ty : G.Adj t y := by
        rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hr] at zr
        exact zr.symm
      exact small_pair h board out (Finset.disjoint_right.mp xy.1 yy)
        (Finset.disjoint_left.mp yd.1 yy) xd cx (small.1 s sx v vx sv) ux st.2.2 ty su uv root count
    exact small_group h board out xy xd yd root count cx (small.2.1.1 s sx)
  have del : S \ {t} = (S \ A) ∪ {y} ∪ D := by unfold D; grind
  have ay : alpha G {y} ≤ 1 := alpha_le fun _ hi => (Finset.card_le_card hi.1).trans (by simp)
  apply h.fail
  refine ⟨h.hs,h.ht,h.hy,h.hst,h.hsy,h.hty,?_⟩
  rw [← om.alpha_sdiff, del, alpha_apart (apart_union_left.mpr ⟨xd,yd⟩), alpha_apart xy]
  unfold D at score
  omega

end FoolsSolitaire
