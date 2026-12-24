module

public import LeanPractice.FoolsSolitaire.Nested.BothGeometry

/-! # Two large branches between the wings -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B E C X Z D F L H J : Finset V} {s t y u v c z w l m : V}

-- Each component supplies two independent endpoints for the two openings.
private def Cover (G : SimpleGraph V) (D H J : Finset V) : Prop :=
  ∃ a b, Earn G D H a ∧ Earn G D J b ∧ 2 * alpha G D ≤ a + b

private theorem combine {I K : Finset V} (a : Cover G D H J) (b : Cover G F I K)
    (sep : Apart G D F) : Cover G (D ∪ F) (H ∪ I) (J ∪ K) := by
  obtain ⟨p,q,hp,hq,ad⟩ := a
  obtain ⟨r,k,hr,hk,af⟩ := b
  refine ⟨_, _, earn_apart hp hr sep, earn_apart hq hk sep, ?_⟩
  rw [alpha_apart sep]
  omega

private theorem pair_cover (conn : Connected G D) (p : P G D s v) :
    Cover G D {s} {s,v} := by
  obtain ⟨hs,hv,_,bound⟩ := p
  exact ⟨_, _, earn_opt conn (Finset.singleton_subset_iff.mpr hs) (.inl (by simp)),
    earn_opt conn (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr hv))
      (.inl (by simp)), by omega⟩

private theorem leaves (ind : Independent G L L) : Cover G L ∅ ∅ := by
  have keep : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  exact ⟨_, _, keep, keep, by omega⟩

private theorem move {a b d : V} (ab : G.Adj a b) (bd : G.Adj b d)
    (ha : a ∈ S) (hb : b ∈ S) (valid : H ⊆ S) (free : a ∉ H) (mid : b ∉ H)
    (hole : d ∈ H) (eq : jump H a b d = J) : Step G S H J :=
  ⟨a,b,d,⟨valid,ha,hb,valid hole,ab.ne,by grind,bd.ne,ab,bd,free,mid,hole⟩,eq.symm⟩

private theorem openings (hy : y ∈ S) (board : S \ {y} = X ∪ Z ∪ (D ∪ F ∪ L))
    (xz : Disjoint X Z) (df : Disjoint D F) (away : Disjoint (X ∪ Z) (D ∪ F ∪ L))
    (sx : s ∈ X) (ux : u ∈ X) (vx : v ∈ X) (sv : s ≠ v) (tz : t ∈ Z) (cz : c ∈ Z)
    (su : G.Adj s u) (uv : G.Adj u v) (tc : G.Adj t c) (sy : G.Adj s y) (ty : G.Adj t y)
    (yz : G.Adj y z) (zw : Edge G D z w) (yl : G.Adj y l) (lm : Edge G F l m) :
    Reach G S {s,t} {s,t,y,z,m} ∧ Reach G S {s,t,y} {s,v,t,c,y,z,w,l} := by
  obtain ⟨zd,wd,zw⟩ := zw
  obtain ⟨lf,mf,lm⟩ := lm
  have dis := Finset.disjoint_left.mp xz
  have diff := Finset.disjoint_left.mp df
  have cross : ∀ a ∈ X ∪ Z, ∀ b ∈ D ∪ F, a ≠ b := by
    intro a ha b hb eq
    exact Finset.disjoint_left.mp away ha (by rw [eq]; exact Finset.mem_union_left _ hb)
  have side (a : V) (ha : a ∈ X ∪ Z) : a ∈ S ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w ∧ a ≠ l ∧ a ≠ m := by
    have inside : a ∈ S \ {y} := board.symm ▸ Finset.mem_union_left _ ha
    exact ⟨(Finset.mem_sdiff.mp inside).1, by simpa using (Finset.mem_sdiff.mp inside).2,
      cross a ha z (by simp [zd]), cross a ha w (by simp [wd]),
      cross a ha l (by simp [lf]), cross a ha m (by simp [mf])⟩
  have hs := side s (Finset.mem_union_left _ sx)
  have hu := side u (Finset.mem_union_left _ ux)
  have hv := side v (Finset.mem_union_left _ vx)
  have ht := side t (Finset.mem_union_right _ tz)
  have hc := side c (Finset.mem_union_right _ cz)
  have center (a : V) (ha : a ∈ D ∪ F) : a ∈ S ∧ a ≠ y := by
    have mem : a ∈ S \ {y} := by rw [board]; grind
    simpa using mem
  have hz := center z (Finset.mem_union_left _ zd)
  have hw := center w (Finset.mem_union_left _ wd)
  have hl := center l (Finset.mem_union_right _ lf)
  have hm := center m (Finset.mem_union_right _ mf)
  have ns := su.ne
  have nu := uv.ne
  have nt := tc.ne
  have nz := zw.ne
  have nl := lm.ne
  have wl : w ≠ l := fun eq => diff wd (eq ▸ lf)
  have zl : z ≠ l := fun eq => diff zd (eq ▸ lf)
  have zm : z ≠ m := fun eq => diff zd (eq ▸ mf)
  have st : s ≠ t := fun eq => dis sx (eq ▸ tz)
  have sc : s ≠ c := fun eq => dis sx (eq ▸ cz)
  have ut : u ≠ t := fun eq => dis ux (eq ▸ tz)
  have uc : u ≠ c := fun eq => dis ux (eq ▸ cz)
  have vt : v ≠ t := fun eq => dis vx (eq ▸ tz)
  have vc : v ≠ c := fun eq => dis vx (eq ▸ cz)
  clear side center cross dis diff
  have a : Step G S {s,t} {s,z,y} := by
    apply move yz.symm ty.symm
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have b : Step G S {s,z,y} {s,z,m,l} := by
    apply move lm.symm yl.symm
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have d : Step G S {s,z,m,l} {s,t,y,z,m} := by
    apply move ty yl
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have e : Step G S {s,t,y} {u,v,t,y} := by
    apply move uv.symm su.symm
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have f₁ : Step G S {u,v,t,y} {u,v,t,w,z} := by
    apply move zw.symm yz.symm
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have g : Step G S {u,v,t,w,z} {u,v,w,z,l,y} := by
    apply move yl.symm ty.symm
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have i : Step G S {u,v,w,z,l,y} {u,v,w,z,l,c,t} := by
    apply move tc.symm ty
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  have j : Step G S {u,v,w,z,l,c,t} {s,v,t,c,y,z,w,l} := by
    apply move sy.symm su
    all_goals first | (ext x; simp [jump]; grind only) | (simp; done) | (simp; grind) | grind
  exact ⟨(a.reach.tail b).tail d, (((e.reach.tail f₁).tail g).tail i).tail j⟩

private theorem finish (h : BadQ G S s t y)
    (first : Reach G S {s,t} {s,t,y,z,m})
    (second : Reach G S {s,t,y} {s,v,t,c,y,z,w,l})
    (scores : Cover G (S \ {y}) ({s} ∪ {t} ∪ ({z} ∪ {m} ∪ ∅))
      ({s,v} ∪ {t,c} ∪ ({z,w} ∪ {l} ∪ ∅)))
    (hv : v ≠ y) (hc : c ≠ y) (hz : z ≠ y) (hw : w ≠ y) (hl : l ≠ y) (hm : m ≠ y) :
    False := by
  obtain ⟨a,b,ea,eb,bound⟩ := scores
  have hs := h.hsy
  have ht := h.hty
  have wf := first.wellFormed.2
  have wg := second.wellFormed.2
  unfold WellFormed at wf wg
  have restrict {K : Finset V} (sub : K ⊆ S) : K ∩ (S \ {y}) = K \ {y} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1,sub a.1,a.2⟩⟩
  have one := earn_after first Finset.sdiff_subset
    (by rw [restrict wf]; ext x; simp; grind only) (by intro x hx; simp at hx; simp [hx]) ea
  have two := earn_after second Finset.sdiff_subset
    (by rw [restrict wg]; ext x; simp; grind only) (by intro x hx; simp at hx; simp [hx]) eb
  have total := alpha_delete_one G S y
  apply h.fail
  refine ⟨h.hs,h.ht,h.hy,h.hst,hs,ht,?_⟩
  omega

theorem both_two (h : BadQ G S s t y) (left : Wing G S s t y A B)
    (right : Wing G S t s y E C) (no : ¬ G.Adj s t)
    (k : (largeParts G ((A ∩ E) \ {y})).card = 2) : False := by
  obtain ⟨split, dis, da, de, cx, ct, cy, hy, sy, ty, cross, xa, xe⟩ :=
    both_layout h left right
  have sides : Apart G (S \ A) (S \ E) := by
    refine ⟨dis, fun i hi j hj adj => ?_⟩
    obtain ⟨rfl,rfl⟩ := cross i hi j hj adj
    exact no adj
  have mid : Apart G ((S \ A) ∪ (S \ E)) ((A ∩ E) \ {y}) := by
    refine apart_union_left.mpr ⟨⟨da.mono_right Finset.sdiff_subset, ?_⟩,
      ⟨de.mono_right Finset.sdiff_subset, ?_⟩⟩
    · intro i hi j hj e
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr
        (xa i hi j (Finset.mem_sdiff.mp hj).1 e).2)
    · intro i hi j hj e
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr
        (xe i hi j (Finset.mem_sdiff.mp hj).1 e).2)
  have root : RootedAt G y ((A ∩ E) \ {y}) :=
    ⟨by simp, by rwa [show insert y ((A ∩ E) \ {y}) = A ∩ E by grind]⟩
  obtain ⟨D,F,L,z,w,l,m,hd,hf,_,yz,zw,yl,lm,_,pieces,df,dl,fl,_,ind⟩ :=
    large_two root k
  have board : S \ {y} = (S \ A) ∪ (S \ E) ∪ (D ∪ F ∪ L) := by
    rw [← pieces]
    grind
  rw [pieces] at mid
  obtain ⟨_,_,_,_,_,u,v,ls,_,_,out,_,su,⟨ub,vb,uv⟩,_⟩ := wing_side h left
  obtain ⟨_,_,_,_,_,c,_,rs,_,_,_,_,tc,⟨cc,_,_⟩,_⟩ := wing_side (badQ_swap h) right
  have sx : s ∈ S \ A := by rw [ls]; simp
  have ux : u ∈ S \ A := by rw [ls]; simp [ub]
  have vx : v ∈ S \ A := by rw [ls]; simp [vb]
  have sv : s ≠ v := by grind
  have tz : t ∈ S \ E := by rw [rs]; simp
  have cz : c ∈ S \ E := by rw [rs]; simp [cc]
  obtain ⟨first,second⟩ := openings h.hy board dis df.1 mid.1 sx ux vx sv tz cz
    su uv tc sy ty yz zw yl lm
  have small {U : Finset V} (conn : Connected G U) (sub : U ⊆ S \ {y})
      {i j : V} (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) : PairBound G U :=
    (below_piece h.below conn (sub.trans Finset.sdiff_subset) h.hy
      (fun mem => (Finset.mem_sdiff.mp (sub mem)).2 (by simp))
      (Finset.one_lt_card.mpr ⟨i,hi,j,hj,ne⟩)).1
  have xs : S \ A ⊆ S \ {y} := by
    rw [board]
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have ts : S \ E ⊆ S \ {y} := by
    rw [board]
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have ds : D ⊆ S \ {y} := by
    rw [board]
    intro i hi
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  have fs : F ⊆ S \ {y} := by
    rw [board]
    intro i hi
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have cd := (mem_parts_iff.mp (mem_largeParts.mp hd).1).1
  have cf := (mem_parts_iff.mp (mem_largeParts.mp hf).1).1
  have px := small cx xs sx vx sv s sx v vx sv
  have pt := small ct ts tz cz tc.ne t tz c cz tc.ne
  have pd := small cd ds zw.1 zw.2.1 zw.2.2.ne z zw.1 w zw.2.1 zw.2.2.ne
  have pf := small cf fs lm.1 lm.2.1 lm.2.2.ne
  have sum := (letters_edge cf pf lm).1
  have last : Cover G F {m} {l} :=
    ⟨_, _, earn_opt cf (Finset.singleton_subset_iff.mpr lm.2.1) (.inl (by simp)),
      earn_opt cf (Finset.singleton_subset_iff.mpr lm.1) (.inl (by simp)), by omega⟩
  have scores := combine (combine (pair_cover cx px) (pair_cover ct pt) sides)
    (combine (combine (pair_cover cd pd) last df) (leaves ind) (apart_union_left.mpr ⟨dl,fl⟩)) mid
  rw [← board] at scores
  have away {i : V} (hi : i ∈ S \ {y}) : i ≠ y := by simpa using (Finset.mem_sdiff.mp hi).2
  exact finish h first second scores (away (xs vx)) (away (ts cz)) (away (ds zw.1))
    (away (ds zw.2.1)) (away (fs lm.1)) (away (fs lm.2.1))

end FoolsSolitaire
