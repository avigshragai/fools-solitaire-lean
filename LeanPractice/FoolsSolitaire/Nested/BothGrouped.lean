module

public import LeanPractice.FoolsSolitaire.Nested.BothGeometry

/-! # Grouping the remaining central branches in §4.3 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B E C L H D R J K : Finset V} {s t y u v c z w : V}

private theorem grouped_move {a b d : V} (play : Reach G S H J)
    (ha : a ∈ S) (hb : b ∈ S) (ab : G.Adj a b) (bd : G.Adj b d)
    (fa : a ∉ J) (fb : b ∉ J) (hd : d ∈ J) (eq : jump J a b d = K) :
    Reach G S H K := by
  have valid := play.wellFormed.2
  have move : Legal G S J a b d :=
    ⟨valid, ha, hb, valid hd, ab.ne, by grind, bd.ne, ab, bd, fa, fb, hd⟩
  rw [← eq]
  exact play.tail move.step

private theorem grouped_rows (h : BadQ G S s t y)
    (sy : G.Adj s y) (ty : G.Adj t y) (su : G.Adj s u) (uv : Edge G B u v)
    (tc : Edge G H t c) (yz : G.Adj y z) (zw : Edge G D z w)
    (bs : B ⊆ S) (hs : H ⊆ S) (ds : D ⊆ S)
    (bh : Disjoint B H) (bd : Disjoint B D) (hd : Disjoint H D)
    (os : s ∉ B ∪ H ∪ D) (oy : y ∉ B ∪ H ∪ D) :
    Reach G S {s,t} (insert s (insert y (({v} ∪ {t,c}) ∪ {z}))) ∧
    Reach G S {s,t,y} (insert s (insert y (({u,v} ∪ {t}) ∪ {w}))) := by
  obtain ⟨ub, vb, e⟩ := uv
  obtain ⟨th, ch, f⟩ := tc
  obtain ⟨zd, wd, g⟩ := zw
  have db := Finset.disjoint_left.mp bh
  have dd := Finset.disjoint_left.mp bd
  have dh := Finset.disjoint_left.mp hd
  have ne := h.hsy
  have hs' := h.hs
  have hy := h.hy
  have distinct := g.ne
  have diff := e.ne
  have i : Reach G S {s,t} {v,u,t} := by
    apply grouped_move (.refl _) (bs vb) (bs ub) e.symm su.symm
    all_goals grind [WellFormed, jump]
  have j : Reach G S {s,t} {z,y,v,u} := by
    apply grouped_move i (ds zd) hy yz.symm ty.symm
    all_goals grind [jump]
  have k : Reach G S {s,t} {c,t,z,v,u} := by
    apply grouped_move j (hs ch) (hs th) f.symm ty
    all_goals grind [jump]
  have m : Reach G S {s,t,y} {v,u,t,y} := by
    apply grouped_move (.refl _) (bs vb) (bs ub) e.symm su.symm
    all_goals grind [WellFormed, jump]
  have n : Reach G S {s,t,y} {w,z,v,u,t} := by
    apply grouped_move m (ds wd) (ds zd) g.symm yz.symm
    all_goals grind [jump]
  constructor
  · apply grouped_move k hy hs' sy.symm su
    all_goals grind (gen := 16) [jump]
  · apply grouped_move n hs' hy sy yz
    · grind
    · grind
    · simp
    · have uz : u ≠ z := fun eq => dd ub (eq.symm ▸ zd)
      have vz : v ≠ z := fun eq => dd vb (eq.symm ▸ zd)
      have tz : t ≠ z := fun eq => dh th (eq.symm ▸ zd)
      ext x
      simp only [jump, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton]
      grind

private theorem grouped_finish {P : Finset V} (h : BadQ G S s t y)
    (cb : Connected G B) (ch : Connected G H) (cd : Connected G D)
    (ind : Independent G L L) (bl : Apart G B L) (bh : Apart G (B ∪ L) H)
    (ad : Apart G (B ∪ L ∪ H) D) (ar : Apart G (B ∪ L ∪ H ∪ D) R)
    (root : RootedAt G y R) (count : (largeParts G R).card ≠ 1)
    (split : S \ {s,y} = B ∪ L ∪ H ∪ D ∪ R)
    (jb : J ⊆ B) (kh : K ⊆ H) (pd : P ⊆ D)
    (nj : J.Nonempty) (nk : K.Nonempty) (np : P.Nonempty)
    {I : Finset V} (play : Reach G S I (insert s (insert y (J ∪ K ∪ P)))) :
    2 * f G B J + 2 * L.card + 2 * f G H K + 2 * f G D P + alpha G R ≤
      2 * f G S I := by
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have left := earn_apart (earn_opt cb jb (.inl nj)) fixed bl
  rw [Finset.union_empty] at left
  have all := earn_apart (earn_apart left (earn_opt ch kh (.inl nk)) bh)
    (earn_opt cd pd (.inl np)) ad
  have hy := h.hy
  have ne := h.hsy
  have sub : B ∪ L ∪ H ∪ D ⊆ S \ {s,y} := split.symm ▸ Finset.subset_union_left
  have valid : J ∪ K ∪ P ⊆ B ∪ L ∪ H ∪ D :=
    Finset.union_subset_union (Finset.union_subset_union (jb.trans Finset.subset_union_left) kh) pd
  have holes := valid.trans sub
  refine rooted_batch_finish h.below root count ar (by grind) all play ?_ ?_ ?_
  all_goals rw [← split]; grind

private theorem grouped_pair {a b : V} (h : BadQ G S s t y)
    (conn : Connected G D) (sub : D ⊆ S) (out : s ∉ D) (edge : Edge G D a b) :
    PairBound G D :=
  (below_piece h.below conn sub h.hs out
    (Finset.one_lt_card.mpr ⟨a, edge.1, b, edge.2.1, edge.2.2.ne⟩)).1

theorem both_grouped (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (r : Wing G S t s y E C) (_st : ¬ G.Adj s t)
    (pos : 0 < (largeParts G ((A ∩ E) \ {y})).card)
    (two : (largeParts G ((A ∩ E) \ {y})).card ≠ 2) : False := by
  obtain ⟨layout, sides, _, _, _, ch, cm, ym, sy, ty, _, _, contact⟩ := both_layout h l r
  obtain ⟨_, _, _, _, L, u, v, left, ind, bl, out, cb, su, uv, ab⟩ := wing_side h l
  obtain ⟨_, _, _, _, M, c, _, right, _, _, _, _, tc, ce, _⟩ := wing_side (badQ_swap h) r
  have ct : Edge G (S \ E) t c := by
    rw [right]
    exact ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_union_left _ ce.1), tc⟩
  let T := (A ∩ E) \ {y}
  have rt : RootedAt G y T := by
    refine ⟨by simp [T], ?_⟩
    rwa [show insert y T = A ∩ E by unfold T; grind]
  obtain ⟨D, big⟩ := Finset.card_pos.mp pos
  obtain ⟨peel, dr, root, erase⟩ := large_peel rt big
  have count : (largeParts G (T \ D)).card ≠ 1 := by
    rw [erase, Finset.card_erase_of_mem big]
    omega
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  obtain ⟨z, w, yz, zw⟩ := rooted_pair rt part size
  have cd := (mem_parts_iff.mp part).1
  have asub := (part_split l.part).1
  have dsides := Finset.disjoint_left.mp sides
  have inside : S \ E ⊆ A := by grind
  have bh := apart_subset_right (apart_symm ab) inside
  have bt : Apart G (B ∪ L) T := apart_subset_right (apart_symm ab)
    (Finset.sdiff_subset.trans Finset.inter_subset_left)
  have ht : Apart G (S \ E) T := by
    refine ⟨Finset.disjoint_left.mpr (by unfold T; grind), ?_⟩
    intro a ha b hb adj
    obtain ⟨bm, by'⟩ := Finset.mem_sdiff.mp hb
    exact by' (Finset.mem_singleton.mpr (contact a ha b bm adj).2)
  have sep := apart_union_left.mpr ⟨bt, ht⟩
  rw [peel, apart_union_right] at sep
  have ar := apart_union_left.mpr ⟨sep.2, dr⟩
  have split : S \ {s,y} = B ∪ L ∪ (S \ E) ∪ D ∪ (T \ D) := by
    rw [Finset.union_assoc _ D, ← peel]
    unfold T
    have se := r.ht
    have ya := l.hy
    have ye := r.hy
    have sa : s ∉ A := fun a => by simpa using asub a
    ext x
    have h₁ := Finset.ext_iff.mp left x
    have h₂ := Finset.ext_iff.mp layout x
    have h₃ : x ∈ A → x ∈ S := fun a => (Finset.mem_sdiff.mp (asub a)).1
    have h₄ : x = s → x ∉ B ∪ L := by rintro rfl; exact out
    clear * - h₁ h₂ h₃ h₄ se ya ye sa
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_inter] at *
    grind
  have small : B ∪ (S \ E) ∪ D ⊆ S \ {s,y} := by
    rw [split]
    exact (Finset.union_subset_union (Finset.union_subset_union Finset.subset_union_left
      (Finset.Subset.refl _)) (Finset.Subset.refl _)).trans Finset.subset_union_left
  have sub := small.trans Finset.sdiff_subset
  have bs : B ⊆ S := Finset.subset_union_left.trans (Finset.subset_union_left.trans sub)
  have ds : D ⊆ S := Finset.subset_union_right.trans sub
  have os : s ∉ B ∪ (S \ E) ∪ D := fun m => by simpa using small m
  have oy : y ∉ B ∪ (S \ E) ∪ D := fun m => by simpa using small m
  have hs : S \ E ⊆ S := Finset.sdiff_subset
  obtain ⟨bd, hd⟩ := apart_union_left.mp sep.1
  obtain ⟨i, j⟩ := grouped_rows h sy ty su uv ct yz zw bs hs ds
    (apart_union_left.mp bh).1.1 (apart_union_left.mp bd).1.1 hd.1 os oy
  have first := grouped_finish h cb ch cd ind bl bh sep.1 ar root count split
    (Finset.singleton_subset_iff.mpr uv.2.1)
    (Finset.insert_subset ct.1 (Finset.singleton_subset_iff.mpr ct.2.1))
    (Finset.singleton_subset_iff.mpr zw.1) (by simp) (by simp) (by simp) i
  have second := grouped_finish h cb ch cd ind bl bh sep.1 ar root count split
    (Finset.insert_subset uv.1 (Finset.singleton_subset_iff.mpr uv.2.1))
    (Finset.singleton_subset_iff.mpr ct.1)
    (Finset.singleton_subset_iff.mpr zw.2.1) (by simp) (by simp) (by simp) j
  simp only [Finset.mem_union, not_or] at os
  have bscore := (letters_edge cb (grouped_pair h cb bs os.1.1 uv) uv).2.2
  have hscore := (letters_edge ch (grouped_pair h ch hs os.1.2 ct) ct).2.1
  have dscore := (letters_edge cd (grouped_pair h cd ds os.2 zw) zw).1
  obtain ⟨I, hi⟩ := alpha_attained G S
  have omitS : Omissible G S s := ⟨h.hs, I, hi, l.avoid I hi⟩
  have loss := alpha_delete_one G (S \ {s}) y
  rw [omitS.alpha_sdiff, show (S \ {s}) \ {y} = S \ {s,y} by ext; simp [and_assoc],
    split, alpha_apart ar, alpha_apart sep.1, alpha_apart bh, alpha_apart bl] at loss
  have leaves : alpha G L ≤ L.card := alpha_le fun _ hj => Finset.card_le_card hj.1
  exact h.fail ⟨h.hs, h.ht, h.hy, h.hst, h.hsy, h.hty, by omega⟩

end FoolsSolitaire
