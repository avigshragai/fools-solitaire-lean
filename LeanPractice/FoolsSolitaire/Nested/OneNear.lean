module

public import LeanPractice.FoolsSolitaire.Nested.OneGeometry

/-! # A contact edge containing y in the single orientation, §4.4 rows 3–5 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B X Y D H : Finset V} {s t y u v p z c d : V}

private theorem near_step {J : Finset V} {a b r : V}
    (ab : G.Adj a b) (br : G.Adj b r) (ha : a ∈ S) (hb : b ∈ S)
    (valid : H ⊆ S) (free : a ∉ H) (mid : b ∉ H) (hole : r ∈ H)
    (eq : jump H a b r = J) : Step G S H J :=
  ⟨a,b,r,⟨valid,ha,hb,valid hole,ab.ne,by grind,br.ne,ab,br,free,mid,hole⟩,eq.symm⟩

private theorem near_three (st : G.Adj s t) (su : G.Adj s u) (uv : G.Adj u v)
    (tp : G.Adj t p) (pz : G.Adj p z) (sv : s ≠ v)
    (dis : Disjoint ({s,u,v} : Finset V) {p,z})
    (out : t ∉ ({s,u,v,p,z} : Finset V)) (sub : ({s,t,u,v,p,z} : Finset V) ⊆ S)
    (hs : H ⊆ S) (sep : Disjoint H {s,t,u,v,p,z}) :
    Reach G S (insert s (insert t H)) (insert t ({s,v} ∪ {p,z} ∪ H)) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at sub
  rw [disjoint_comm] at sep
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at dis sep
  have ns := su.ne
  have nu := uv.ne
  have np := pz.ne
  have first : Step G S (insert s (insert t H)) (insert v (insert u (insert t H))) := by
    apply near_step uv.symm su.symm <;> grind [jump]
  have second : Step G S (insert v (insert u (insert t H))) ({v,u,p,z} ∪ H) := by
    apply near_step pz.symm tp.symm <;> grind [jump]
  have third : Step G S ({v,u,p,z} ∪ H) (insert t ({s,v} ∪ {p,z} ∪ H)) := by
    apply near_step st.symm su <;> grind [jump]
  exact (first.reach.tail second).tail third

private theorem near_two (tp : G.Adj t p) (pz : G.Adj p z) (tc : G.Adj t c)
    (sub : ({s,t,p,z,c} : Finset V) ⊆ S) (out : s ∉ ({t,p,z,c} : Finset V))
    (tz : t ≠ z) (cp : c ≠ p) (cz : c ≠ z) :
    Reach G S {s,t} {s,t,z,c} := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at sub
  have np := pz.ne
  have nt := tp.ne
  have nc := tc.ne
  have first : Step G S {s,t} {s,z,p} := by
    apply near_step pz.symm tp.symm <;> grind [jump]
  have second : Step G S {s,z,p} {s,t,z,c} := by
    apply near_step tc.symm tp <;> grind [jump]
  exact first.reach.tail second

private theorem near_group (h : BadQ G S s t y) (board : S = insert t (X ∪ Y ∪ D))
    (out : t ∉ X ∪ Y ∪ D) (xy : Apart G X Y) (xd : Apart G X D) (yd : Apart G Y D)
    (cx : Connected G X) (cy : Connected G Y) (root : RootedAt G t D)
    (count : (largeParts G D).card ≠ 1) (px : P G X s v) (ux : u ∈ X)
    (st : G.Adj s t) (su : G.Adj s u) (uv : G.Adj u v)
    (tp : G.Adj t p) (pz : Edge G Y p z) (yy : y ∈ Y)
    (bound : alpha G Y ≤ f G Y {y} + f G Y {p,z}) :
    alpha G X + alpha G Y + alpha G D ≤ f G S {s,t} + f G S {s,t,y} := by
  obtain ⟨sx,vx,sv,bx⟩ := px
  obtain ⟨py,zy,adj⟩ := pz
  have dis := Finset.disjoint_left.mp xy.1
  have first := near_three (S := S) (H := ∅) st su uv tp adj sv
    (Finset.disjoint_left.mpr (by grind)) (by grind) (by grind) (by simp) (by simp)
  have second : Reach G S {s,t,y} {s,t,y} := .refl (by unfold WellFormed; grind)
  have sep := apart_union_left.mpr ⟨xd,yd⟩
  have one := rooted_batch_finish h.below root count sep (by grind)
    (earn_apart (earn_opt cx (Finset.insert_subset sx (Finset.singleton_subset_iff.mpr vx))
      (.inl (by simp))) (earn_opt cy (Finset.insert_subset py (Finset.singleton_subset_iff.mpr zy))
      (.inl (by simp))) xy) first (by grind) (by grind) (by grind)
  have two := rooted_batch_finish h.below root count sep (by grind)
    (earn_apart (earn_opt cx (Finset.singleton_subset_iff.mpr sx) (.inl (by simp)))
      (earn_opt cy (Finset.singleton_subset_iff.mpr yy) (.inl (by simp))) xy)
    second (by grind) (by grind) (by grind)
  rw [show insert t (∅ : Finset V) = {t} from rfl] at one
  omega

private theorem near_pair (h : BadQ G S s t y) (board : S = insert t (X ∪ Y ∪ D))
    (out : t ∉ X ∪ Y ∪ D) (xy : Apart G X Y) (xd : Apart G X D) (yd : Apart G Y D)
    (cx : Connected G X) (cy : Connected G Y) (root : RootedAt G t D)
    (count : (largeParts G D).card = 1) (px : P G X s v) (ux : u ∈ X)
    (st : G.Adj s t) (su : G.Adj s u) (uv : G.Adj u v)
    (tp : G.Adj t p) (pz : Edge G Y p z) (yy : y ∈ Y) (choice : y = p ∨ y = z)
    (bound : alpha G Y ≤ f G Y {p} + f G Y {z}) :
    alpha G X + alpha G Y + alpha G D ≤ f G S {s,t} + f G S {s,t,y} := by
  obtain ⟨C,L,c,d,big,tc,⟨cc,dc,cd⟩,_,split,cl,_,ind⟩ := large_one root count
  obtain ⟨part,size⟩ := mem_largeParts.mp big
  have sub := (part_split part).1
  have conn := (mem_parts_iff.mp part).1
  have ds : D ⊆ S := by grind
  have pair := (below_piece h.below conn (sub.trans ds) h.ht
    (fun ht => root.1 (sub ht)) size).1
  obtain ⟨_,bc,bd⟩ := letters_edge conn pair ⟨cc,dc,cd⟩
  obtain ⟨sx,vx,sv,bx⟩ := px
  obtain ⟨py,zy,adj⟩ := pz
  have hc := sub cc
  have hd := sub dc
  have a := Finset.disjoint_left.mp xy.1
  have b := Finset.disjoint_left.mp xd.1
  have e := Finset.disjoint_left.mp yd.1
  have firstP := near_two (S := S) (s := s) tp adj tc (by grind) (by grind)
    (by grind) (by grind) (by grind)
  have firstZ := near_two (S := S) (s := s) tc cd tp (by grind) (by grind)
    (by grind) (by grind) (by grind)
  have second := near_three (S := S) (H := {y}) st su uv tc cd sv
    (Finset.disjoint_left.mpr (by grind)) (by grind) (by grind) (by grind)
    (Finset.disjoint_left.mpr (by grind))
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have sep := apart_union_left.mpr ⟨xd,yd⟩
  rw [split] at sep
  have finish {H J K M T : Finset V} (play : Reach G S H T)
      (jx : J ⊆ X) (ky : K ⊆ Y) (mc : M ⊆ C)
      (nj : J.Nonempty) (nk : K.Nonempty) (nm : M.Nonempty)
      (eq : T = insert t (J ∪ K ∪ M)) :
      f G X J + f G Y K + f G C M + L.card ≤ f G S H := by
    have earn := earn_apart (earn_apart (earn_opt cx jx (.inl nj))
      (earn_opt cy ky (.inl nk)) xy) (earn_apart (earn_opt conn mc (.inl nm)) fixed cl) sep
    have score := earn_after play (by grind) (by grind) (by grind) earn
    omega
  have two := finish second (Finset.insert_subset sx (Finset.singleton_subset_iff.mpr vx))
    (Finset.singleton_subset_iff.mpr yy)
    (Finset.insert_subset cc (Finset.singleton_subset_iff.mpr dc))
    (by simp) (by simp) (by simp) (by clear * -; grind)
  have leaves : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  rw [split, alpha_apart cl]
  rcases choice with rfl | rfl
  · have one := finish firstP (Finset.singleton_subset_iff.mpr sx)
      (Finset.singleton_subset_iff.mpr zy) (Finset.singleton_subset_iff.mpr cc)
      (by simp) (by simp) (by simp) (by clear * -; grind)
    omega
  · have one := finish firstZ (Finset.singleton_subset_iff.mpr sx)
      (Finset.singleton_subset_iff.mpr py) (Finset.singleton_subset_iff.mpr dc)
      (by simp) (by simp) (by simp) (by clear * -; grind)
    omega

theorem one_near (h : BadQ G S s t y) (w : Wing G S s t y A B)
    (rev : ¬ Good G S t s y) (py : Y ∈ parts G (S \ {t})) (yy : y ∈ Y)
    (tp : G.Adj t p) (pz : Edge G Y p z) (choice : y = p ∨ y = z) : False := by
  obtain ⟨st, _, _, layout⟩ := one_layout h w rev
  obtain ⟨board,out,xy,xd,yd,cx,cy,ry,root⟩ := layout Y py yy
  obtain ⟨_,_,_,_,L,u,v,side,_,_,outside,_,su,⟨ub,vb,uv⟩,_⟩ := wing_side h w
  have sx : s ∈ S \ A := by rw [side]; simp
  have ux : u ∈ S \ A := by rw [side]; grind
  have vx : v ∈ S \ A := by rw [side]; grind
  have sv : s ≠ v := by grind
  have px := (below_piece h.below cx Finset.sdiff_subset h.ht (by simp [w.ht])
    (Finset.one_lt_card.mpr ⟨s,sx,u,ux,su.ne⟩)).1 s sx v vx sv
  have pair := (below_piece h.below cy ((part_split py).1.trans Finset.sdiff_subset)
    h.ht ry.1 (Finset.one_lt_card.mpr ⟨p,pz.1,z,pz.2.1,pz.2.2.ne⟩)).1
  obtain ⟨singles,left,right⟩ := letters_edge cy pair pz
  let D := off S t (S \ A) \ Y
  have score : alpha G (S \ A) + alpha G Y + alpha G D ≤ f G S {s,t} + f G S {s,t,y} := by
    by_cases count : (largeParts G D).card = 1
    · exact near_pair h board out xy xd yd cx cy root count px ux st.2.2 su uv tp pz yy
        choice singles
    apply near_group h board out xy xd yd cx cy root count px ux st.2.2 su uv tp pz yy
    rcases choice with rfl | rfl
    · exact left
    · exact right
  have del : S \ {t} = (S \ A) ∪ Y ∪ D := by
    unfold D
    clear * - board out
    grind
  have bound := alpha_delete_one G S t
  unfold D at del score
  rw [del, alpha_apart (apart_union_left.mpr ⟨xd,yd⟩), alpha_apart xy] at bound
  exact h.fail ⟨h.hs,h.ht,h.hy,h.hst,h.hsy,h.hty,bound.trans (Nat.add_le_add_right score 1)⟩

end FoolsSolitaire
