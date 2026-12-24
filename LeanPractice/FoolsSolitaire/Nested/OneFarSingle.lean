module

public import LeanPractice.FoolsSolitaire.Nested.OneGeometry

/-! # One extra large component with y off the contact edge, §4.4 rows 6–7 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B X Y D : Finset V} {s t y p z c : V}

/-- Swap the two branches to use the same calculation for dct, ptc. -/
private theorem far_open (tp : G.Adj t p) (pz : G.Adj p z) (tc : G.Adj t c)
    (sub : ({s,t,y,p,z,c} : Finset V) ⊆ S)
    (sep : Disjoint ({s,y} : Finset V) {t,p,z,c})
    (tz : t ≠ z) (cp : c ≠ p) (cz : c ≠ z) :
    Reach G S {s,t} {s,t,z,c} ∧ Reach G S {s,t,y} {s,t,z,c,y} := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at sub
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at sep
  have play (H : Finset V) (hs : H ⊆ ({s,y} : Finset V)) :
      Reach G S (insert t H) (insert t (insert z (insert c H))) := by
    have np := pz.ne
    have nt := tp.ne
    have nc := tc.ne
    have first : Step G S (insert t H) (insert z (insert p H)) := by
      refine ⟨z,p,t,⟨?_,?_,?_,?_,np.symm,tz.symm,nt.symm,pz.symm,tp.symm,?_,?_,?_⟩,?_⟩ <;>
        grind [WellFormed, jump]
    have second : Step G S (insert z (insert p H)) (insert t (insert z (insert c H))) := by
      refine ⟨c,t,p,⟨?_,?_,?_,?_,nc.symm,cp,nt,tc.symm,tp,?_,?_,?_⟩,?_⟩ <;>
        grind [WellFormed, jump]
    exact first.reach.tail second
  constructor
  · convert play {s} (by simp) using 1 <;> grind
  · convert play {s,y} (Finset.Subset.refl _) using 1 <;> grind

private theorem far_score (h : BadQ G S s t y) (board : S = insert t (X ∪ Y ∪ D))
    (out : t ∉ X ∪ Y ∪ D) (xy : Apart G X Y) (xd : Apart G X D) (yd : Apart G Y D)
    (cx : Connected G X) (cy : Connected G Y) (root : RootedAt G t D)
    (rs : R G X s) (pair : PairBound G Y) (yy : y ∈ Y)
    (tp : G.Adj t p) (pz : Edge G Y p z) (far : y ∉ ({p,z} : Finset V))
    (count : (largeParts G D).card = 1) :
    alpha G X + alpha G Y + alpha G D ≤ f G S {s,t} + f G S {s,t,y} + 1 := by
  obtain ⟨C,L,c,d,big,tc,⟨cc,dc,cd⟩,_,split,cl,_,ind⟩ := large_one root count
  obtain ⟨part,size⟩ := mem_largeParts.mp big
  have sub := (part_split part).1
  have conn := (mem_parts_iff.mp part).1
  have ds : D ⊆ S := by grind
  have pc := (below_piece h.below conn (sub.trans ds) h.ht
    (fun ht => root.1 (sub ht)) size).1
  have singles := (letters_edge conn pc ⟨cc,dc,cd⟩).1
  obtain ⟨sx,rx⟩ := rs
  obtain ⟨py,zy,adj⟩ := pz
  have hc := sub cc
  have hd := sub dc
  have a := Finset.disjoint_left.mp xy.1
  have b := Finset.disjoint_left.mp xd.1
  have e := Finset.disjoint_left.mp yd.1
  have openC := far_open (S := S) (s := s) (y := y) tp adj tc (by grind)
    (Finset.disjoint_left.mpr (by grind)) (by grind) (by grind) (by grind)
  have openD := far_open (S := S) (s := s) (y := y) tc cd tp (by grind)
    (Finset.disjoint_left.mpr (by grind)) (by grind) (by grind) (by grind)
  rw [Finset.pair_comm d p, Finset.insert_comm d p] at openD
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have sep := apart_union_left.mpr ⟨xd,yd⟩
  rw [split] at sep
  have ex := earn_opt cx (Finset.singleton_subset_iff.mpr sx) (.inl (Finset.singleton_nonempty _))
  have finish {H J T : Finset V} {r : V} (play : Reach G S H T)
      (jy : J ⊆ Y) (nj : J.Nonempty) (rc : r ∈ C)
      (eq : T = insert t ({s} ∪ J ∪ {r})) :
      f G X {s} + f G Y J + f G C {r} + L.card ≤ f G S H := by
    have ec := earn_opt conn (Finset.singleton_subset_iff.mpr rc)
      (.inl (Finset.singleton_nonempty _))
    have earn := earn_apart (earn_apart ex (earn_opt cy jy (.inl nj)) xy)
      (earn_apart ec fixed cl) sep
    have score := earn_after play (by grind) (by grind) (by grind) earn
    omega
  have leaves : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  rw [split, alpha_apart cl]
  have close {q r : V} (qy : q ∈ Y) (ne : q ≠ y) (rc : r ∈ C)
      (high : alpha G C ≤ 2 * f G C {r})
      (plays : Reach G S {s,t} {s,t,q,r} ∧ Reach G S {s,t,y} {s,t,q,r,y}) :
      alpha G X + alpha G Y + (alpha G C + alpha G L) ≤ f G S {s,t} + f G S {s,t,y} + 1 := by
    have bound := (pair q qy y yy ne).2.2.2
    have one := finish plays.1 (Finset.singleton_subset_iff.mpr qy)
      (by simp) rc (by clear * -; grind)
    have two := finish plays.2 (Finset.insert_subset qy (Finset.singleton_subset_iff.mpr yy))
      (by simp) rc (by clear * -; grind)
    omega
  by_cases high : alpha G C ≤ 2 * f G C {c}
  · exact close zy (by clear * - far; grind) cc high openC
  · exact close py (by clear * - far; grind) dc (by omega) openD

theorem one_far_single (h : BadQ G S s t y) (w : Wing G S s t y A B)
    (rev : ¬ Good G S t s y) (py : Y ∈ parts G (S \ {t})) (yy : y ∈ Y)
    (tp : G.Adj t p) (pz : Edge G Y p z) (far : y ∉ ({p,z} : Finset V))
    (count : (largeParts G (off S t (S \ A) \ Y)).card = 1) : False := by
  obtain ⟨_,_,_,layout⟩ := one_layout h w rev
  obtain ⟨board,out,xy,xd,yd,cx,cy,ry,root⟩ := layout Y py yy
  obtain ⟨_,_,_,_,L,u,v,side,_,_,_,_,su,⟨ub,_,_⟩,_⟩ := wing_side h w
  have sx : s ∈ S \ A := by rw [side]; simp
  have ux : u ∈ S \ A := by rw [side]; grind
  have rs := (below_piece h.below cx Finset.sdiff_subset h.ht (by simp [w.ht])
    (Finset.one_lt_card.mpr ⟨s,sx,u,ux,su.ne⟩)).2.1.1 s sx
  have pair := (below_piece h.below cy ((part_split py).1.trans Finset.sdiff_subset)
    h.ht ry.1 (Finset.one_lt_card.mpr ⟨p,pz.1,z,pz.2.1,pz.2.2.ne⟩)).1
  have score := far_score h board out xy xd yd cx cy root rs pair yy tp pz far count
  obtain ⟨I,hi⟩ := alpha_attained G S
  have om : Omissible G S t := ⟨h.ht,I,hi,one_extra_omitted h w rev py yy count I hi⟩
  have del : S \ {t} = (S \ A) ∪ Y ∪ (off S t (S \ A) \ Y) := by
    clear * - board out
    grind
  apply h.fail
  refine ⟨h.hs,h.ht,h.hy,h.hst,h.hsy,h.hty,?_⟩
  rw [← om.alpha_sdiff, del, alpha_apart (apart_union_left.mpr ⟨xd,yd⟩), alpha_apart xy]
  exact score

end FoolsSolitaire
