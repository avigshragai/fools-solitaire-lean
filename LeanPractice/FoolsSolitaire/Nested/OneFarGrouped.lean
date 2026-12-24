module

public import LeanPractice.FoolsSolitaire.Nested.OneGeometry

/-! # Grouped branches with y off the contact edge, §4.4 rows 8–9 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L Y D H J K : Finset V} {s t y u v p z : V}

private theorem far_step {a b r : V}
    (ab : G.Adj a b) (br : G.Adj b r) (ha : a ∈ S) (hb : b ∈ S)
    (valid : H ⊆ S) (free : a ∉ H) (mid : b ∉ H) (hole : r ∈ H)
    (eq : jump H a b r = J) : Step G S H J :=
  ⟨a,b,r,⟨valid,ha,hb,valid hole,ab.ne,by grind,br.ne,ab,br,free,mid,hole⟩,eq.symm⟩

private theorem far_rows (st : G.Adj s t) (su : G.Adj s u) (uv : G.Adj u v)
    (tp : G.Adj t p) (pz : G.Adj p z) (sv : s ≠ v)
    (dis : Disjoint ({s,u,v} : Finset V) {p,z})
    (out : t ∉ ({s,u,v,p,z} : Finset V)) (sub : ({s,t,u,v,p,z} : Finset V) ⊆ S)
    (hs : H ⊆ S) (sep : Disjoint H {s,t,u,v,p,z}) :
    Reach G S (insert s (insert t H)) (insert s (insert t ({u,v} ∪ insert z H))) ∧
    Reach G S (insert s (insert t H)) (insert s (insert t ({v} ∪ insert p (insert z H)))) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at sub
  rw [disjoint_comm] at sep
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at dis sep
  have ns := su.ne
  have nu := uv.ne
  have np := pz.ne
  have first : Step G S (insert s (insert t H)) (insert v (insert u (insert t H))) := by
    apply far_step uv.symm su.symm <;> grind [jump]
  have second : Step G S (insert v (insert u (insert t H))) ({v,u,p,z} ∪ H) := by
    apply far_step pz.symm tp.symm <;> grind [jump]
  have play := first.reach.tail second
  constructor
  · apply play.tail
    apply far_step st tp <;> grind [jump]
  · apply play.tail
    apply far_step st.symm su <;> grind [jump]

private theorem far_finish (h : BadQ G S s t y)
    (cb : Connected G B) (cy : Connected G Y) (ind : Independent G L L)
    (bl : Apart G B L) (by' : Apart G (B ∪ L) Y) (ad : Apart G (B ∪ L ∪ Y) D)
    (root : RootedAt G t D) (count : (largeParts G D).card ≠ 1)
    (split : S \ {s,t} = B ∪ L ∪ Y ∪ D)
    (jb : J ⊆ B) (ky : K ⊆ Y) (nj : J.Nonempty) (nk : K.Nonempty)
    (play : Reach G S H (insert s (insert t (J ∪ K)))) :
    2 * f G B J + 2 * L.card + 2 * f G Y K + alpha G D ≤ 2 * f G S H := by
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have left := earn_apart (earn_opt cb jb (.inl nj)) fixed bl
  rw [Finset.union_empty] at left
  have earn := earn_apart left (earn_opt cy ky (.inl nk)) by'
  have sub : B ∪ L ∪ Y ⊆ S \ {s,t} := split.symm ▸ Finset.subset_union_left
  have valid : J ∪ K ⊆ B ∪ L ∪ Y := Finset.union_subset_union (jb.trans Finset.subset_union_left) ky
  have holes := valid.trans sub
  have ht := h.ht
  have ne := h.hst
  refine rooted_batch_finish h.below root count ad (by grind) earn play ?_ ?_ ?_
  all_goals rw [← split]; grind

theorem one_far_grouped (h : BadQ G S s t y) (w : Wing G S s t y A B)
    (rev : ¬ Good G S t s y) (py : Y ∈ parts G (S \ {t})) (yy : y ∈ Y)
    (tp : G.Adj t p) (pz : Edge G Y p z) (far : y ∉ ({p,z} : Finset V))
    (count : (largeParts G (off S t (S \ A) \ Y)).card ≠ 1) : False := by
  obtain ⟨st,_,_,layout⟩ := one_layout h w rev
  obtain ⟨board,out,xy,xd,yd,_,cy,ry,root⟩ := layout Y py yy
  obtain ⟨_,_,_,_,L,u,v,side,ind,bl,os,cb,su,uv,_⟩ := wing_side h w
  let D := off S t (S \ A) \ Y
  have small : B ∪ L ⊆ S \ A := by rw [side]; exact Finset.subset_insert _ _
  have by' := apart_subset_left xy small
  have ad := apart_union_left.mpr ⟨apart_subset_left xd small,yd⟩
  have sx : s ∈ S \ A := by rw [side]; simp
  have sy := Finset.disjoint_left.mp xy.1 sx
  have sd := Finset.disjoint_left.mp xd.1 sx
  have split : S \ {s,t} = B ∪ L ∪ Y ∪ D := by
    unfold D
    clear * - board out side os sy sd
    grind
  have bs : B ⊆ S := Finset.subset_union_left.trans (small.trans Finset.sdiff_subset)
  have ys := (part_split py).1.trans (Finset.sdiff_subset : S \ {t} ⊆ S)
  have pb := (below_piece h.below cb bs h.hs (by grind)
    (Finset.one_lt_card.mpr ⟨u,uv.1,v,uv.2.1,uv.2.2.ne⟩)).1
  have iy := below_piece h.below cy ys h.ht ry.1
    (Finset.one_lt_card.mpr ⟨p,pz.1,z,pz.2.1,pz.2.2.ne⟩)
  have edge := (letters_edge cb pb uv).2.2
  obtain ⟨ub,vb,e⟩ := uv
  obtain ⟨pm,zm,a⟩ := pz
  have ux := small (Finset.mem_union_left L ub)
  have vx := small (Finset.mem_union_left L vb)
  have sep := Finset.disjoint_left.mp xy.1
  have rows (H : Finset V) := far_rows (H := H) (S := S) st.2.2 su e tp a (by grind)
    (Finset.disjoint_left.mpr (by grind)) (by grind)
    (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h.hs,h.ht,bs ub,bs vb,ys pm,ys zm⟩)
  have first := rows ∅ (Finset.empty_subset S) (by simp)
  rw [show insert t (∅ : Finset V) = {t} by simp,
    show insert z (∅ : Finset V) = {z} by simp] at first
  have second := rows {y} (Finset.singleton_subset_iff.mpr h.hy)
    (by rw [Finset.disjoint_singleton_left]
        have ne := h.hty
        clear * - ne sep sx ux vx yy far
        grind)
  obtain ⟨I,hi⟩ := alpha_attained G S
  have omitS : Omissible G S s := ⟨h.hs,I,hi,w.avoid I hi⟩
  have loss := alpha_delete_one G (S \ {s}) t
  rw [omitS.alpha_sdiff, show (S \ {s}) \ {t} = S \ {s,t} by ext; simp [and_assoc],
    split, alpha_apart ad, alpha_apart by', alpha_apart bl] at loss
  have leaves : alpha G L ≤ L.card := alpha_le fun _ hj => Finset.card_le_card hj.1
  apply h.fail
  refine ⟨h.hs,h.ht,h.hy,h.hst,h.hsy,h.hty,?_⟩
  have zy : z ≠ y := by grind
  have pzy := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr zm)
  have uy := Finset.insert_subset ub (Finset.singleton_subset_iff.mpr vb)
  have zys := Finset.insert_subset zm (Finset.singleton_subset_iff.mpr yy)
  by_cases high : alpha G B ≤ 2 * f G B {u,v}
  · have pair := (iy.1 z zm y yy zy).2.2.2
    have one := far_finish h cb cy ind bl by' ad root count split uy
      (Finset.singleton_subset_iff.mpr zm) (by simp) (by simp) first.1
    have two := far_finish h cb cy ind bl by' ad root count split uy zys
      (by simp) (by simp) second.1
    omega
  · have nested := (iy.2.2.1 p pm z zm y yy a.ne (by grind) zy).2.2.2.2.2.2
    have one := far_finish h cb cy ind bl by' ad root count split
      (Finset.singleton_subset_iff.mpr vb) pzy (by simp) (by simp) first.2
    have two := far_finish h cb cy ind bl by' ad root count split
      (Finset.singleton_subset_iff.mpr vb) (Finset.insert_subset pm zys)
      (by simp) (by simp) second.2
    omega

end FoolsSolitaire
