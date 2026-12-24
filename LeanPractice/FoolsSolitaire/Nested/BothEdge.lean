module

public import LeanPractice.FoolsSolitaire.Nested.BothGeometry

/-! # Both orientations with adjacent pivots -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B E C L M Y H J K : Finset V} {s t y u v c d : V}

private theorem push_move {p q r : V} (play : Reach G S H K)
    (pq : G.Adj p q) (qr : G.Adj q r) (hp : p ∈ S) (hq : q ∈ S)
    (fp : p ∉ K) (fq : q ∉ K) (hr : r ∈ K) :
    Reach G S H (jump K p q r) := by
  have valid := play.wellFormed.2
  have legal : Legal G S K p q r :=
    ⟨valid, hp, hq, valid hr, pq.ne, by grind, qr.ne, pq, qr, fp, fq, hr⟩
  exact play.tail legal.step

private theorem openings (h : BadQ G S s t y) (st : G.Adj s t)
    (sy : G.Adj s y) (ty : G.Adj t y) (su : G.Adj s u) (tc : G.Adj t c)
    (uv : Edge G B u v) (cd : Edge G C c d) (ym : y ∈ Y)
    (sub : B ∪ C ∪ Y ⊆ S \ {s,t}) (bc : Disjoint B C) (sep : Disjoint (B ∪ C) Y) :
    Reach G S {s,t,y} (insert s (insert t ({v} ∪ {c,d} ∪ {y}))) ∧
    Reach G S {s,t} (insert s (insert t ({u,v} ∪ {c} ∪ ∅))) ∧
    ∀ z ∈ Y, G.Adj y z → Reach G S {s,t} (insert s (insert t ({u} ∪ {c} ∪ {z}))) := by
  obtain ⟨ub, vb, e⟩ := uv
  obtain ⟨cc, dc, a⟩ := cd
  have dis := Finset.disjoint_left.mp bc
  have out := Finset.disjoint_left.mp sep
  have bu : u ∈ B ∪ C := Finset.mem_union_left _ ub
  have bv : v ∈ B ∪ C := Finset.mem_union_left _ vb
  have bc' : c ∈ B ∪ C := Finset.mem_union_right _ cc
  have bd : d ∈ B ∪ C := Finset.mem_union_right _ dc
  have us := sub (Finset.mem_union_left _ bu)
  have vs := sub (Finset.mem_union_left _ bv)
  have cs := sub (Finset.mem_union_left _ bc')
  have ds := sub (Finset.mem_union_left _ bd)
  have ne := e.ne
  have nd := a.ne
  have ns := sy.ne
  have nt := ty.ne
  have nst := st.ne
  have hs := h.hs
  have ht := h.ht
  have hy := h.hy
  have first : Reach G S {s,t} {s,t} := .refl (by unfold WellFormed; grind)
  have second : Reach G S {s,t,y} {s,t,y} := .refl (by unfold WellFormed; grind)
  refine ⟨?_, ?_, ?_⟩
  · have p := push_move second e.symm su.symm (by grind) (by grind) (by grind) (by grind) (by simp)
    have q := push_move p a.symm tc.symm (by grind) (by grind)
      (by grind [jump]) (by grind [jump]) (by grind [jump])
    convert push_move q st.symm su ht hs (by grind [jump]) (by grind [jump])
      (by grind [jump]) using 1
    ext
    simp only [jump, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
      Finset.mem_singleton]
    grind
  · have p := push_move first e.symm su.symm (by grind) (by grind) (by grind) (by grind) (by simp)
    have q := push_move p sy ty.symm hs hy (by grind [jump]) (by grind [jump])
      (by simp [jump, nst.symm])
    convert push_move q tc.symm ty (by grind) ht (by grind [jump]) (by grind [jump])
      (by grind [jump]) using 1
    ext
    simp only [jump, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
      Finset.mem_singleton, Finset.notMem_empty]
    grind
  · intro z zm yz
    have zs := sub (Finset.mem_union_right _ zm)
    have nz := yz.ne
    have p := push_move first yz.symm ty.symm (by grind) hy (by grind) (by grind) (by simp)
    have q := push_move p tc.symm st.symm (by grind) ht
      (by grind [jump]) (by grind [jump]) (by grind [jump])
    convert push_move q su.symm sy (by grind) hs (by grind [jump]) (by grind [jump])
      (by grind [jump]) using 1
    ext
    simp only [jump, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
      Finset.mem_singleton]
    grind

private theorem side_score (cb : Connected G B) (ind : Independent G L L)
    (sep : Apart G B L) (sub : J ⊆ B) (ne : J.Nonempty) :
    Earn G (B ∪ L) J (2 * f G B J + 2 * L.card) := by
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  simpa using earn_apart (earn_opt cb sub (.inl ne)) fixed sep

private theorem frozen {D F N : Finset V} {i j k : ℕ}
    (split : S \ {s,t} = D ∪ F ∪ Y) (df : Apart G D F) (sep : Apart G (D ∪ F) Y)
    (left : Earn G D J i) (right : Earn G F K j) (mid : Earn G Y N k)
    (play : Reach G S H (insert s (insert t (J ∪ K ∪ N)))) :
    i + j + k ≤ 2 * f G S H := by
  have all := earn_apart (earn_apart left right df) mid sep
  rw [← split] at all
  have valid : J ∪ K ∪ N ⊆ S \ {s,t} := by
    obtain ⟨_, p, _⟩ := all
    exact p.wellFormed.1
  exact earn_after play Finset.sdiff_subset (by grind) (by grind) all

private theorem score_rows (h : BadQ G S s t y) (st : G.Adj s t)
    (sy : G.Adj s y) (ty : G.Adj t y) (su : G.Adj s u) (tc : G.Adj t c)
    (uv : Edge G B u v) (cd : Edge G C c d) (ym : y ∈ Y)
    (cb : Connected G B) (cc : Connected G C) (cy : Connected G Y)
    (il : Independent G L L) (im : Independent G M M)
    (bl : Apart G B L) (cm : Apart G C M)
    (split : S \ {s,t} = (B ∪ L) ∪ (C ∪ M) ∪ Y)
    (df : Apart G (B ∪ L) (C ∪ M)) (sep : Apart G ((B ∪ L) ∪ (C ∪ M)) Y)
    (total : alpha G S = alpha G (B ∪ L) + alpha G (C ∪ M) + alpha G Y) :
    False := by
  have sub : B ∪ C ∪ Y ⊆ S \ {s,t} := by rw [split]; grind
  have bc := apart_subset_right (apart_subset_left df Finset.subset_union_left)
    Finset.subset_union_left
  obtain ⟨second, single, large⟩ := openings h st sy ty su tc uv cd ym sub bc.1
    (apart_subset_left sep (show B ∪ C ⊆ _ by grind)).1
  have pair {D : Finset V} {x w : V} (conn : Connected G D) (inside : D ⊆ B ∪ C ∪ Y)
      (edge : Edge G D x w) : PairBound G D := by
    have small := inside.trans sub
    exact (below_piece h.below conn (small.trans Finset.sdiff_subset) h.hs
      (fun hs => by simpa using small hs)
      (Finset.one_lt_card.mpr ⟨x, edge.1, w, edge.2.1, edge.2.2.ne⟩)).1
  obtain ⟨sumB, _, sumW⟩ := letters_edge cb (pair cb (by grind) uv) uv
  have sumC := (letters_edge cc (pair cc (by grind) cd) cd).2.1
  have leaves {D : Finset V} (ind : Independent G D D) : alpha G D = D.card :=
    le_antisymm (alpha_le fun _ hj => Finset.card_le_card hj.1) ind.card_le_alpha
  rw [alpha_apart bl, alpha_apart cm, leaves il, leaves im] at total
  have gameII := frozen split df sep
    (side_score cb il bl (Finset.singleton_subset_iff.mpr uv.2.1) (Finset.singleton_nonempty _))
    (side_score cc im cm (Finset.insert_subset cd.1 (Finset.singleton_subset_iff.mpr cd.2.1))
      (Finset.insert_nonempty _ _))
    (earn_opt cy (Finset.singleton_subset_iff.mpr ym) (.inl (Finset.singleton_nonempty _))) second
  have right := side_score cc im cm (Finset.singleton_subset_iff.mpr cd.1)
    (Finset.singleton_nonempty _)
  apply h.fail
  refine ⟨h.hs, h.ht, h.hy, h.hst, h.hsy, h.hty, ?_⟩
  by_cases size : 2 ≤ Y.card
  · obtain ⟨z, zm, yz⟩ := connected_neighbor cy size ym
    have edge : Edge G Y y z := ⟨ym, zm, yz⟩
    have sumY := (letters_edge cy (pair cy Finset.subset_union_right edge) edge).1
    have gameI := frozen split df sep
      (side_score cb il bl (Finset.singleton_subset_iff.mpr uv.1) (Finset.singleton_nonempty _))
      right (earn_opt cy (Finset.singleton_subset_iff.mpr zm) (.inl (Finset.singleton_nonempty _)))
      (large z zm yz)
    omega
  · have ind : Independent G Y Y := by
      refine ⟨Finset.Subset.refl _, fun a ha b hb ab => ?_⟩
      exact size (Finset.one_lt_card.mpr ⟨a, ha, b, hb, ab.ne⟩)
    have fixed : Earn G Y ∅ (2 * Y.card) := by
      simpa [pegs] using earn_fixed (G := G) (D := Y) (H := ∅)
        (Finset.empty_subset _) (by simpa [pegs] using ind)
    have gameI := frozen split df sep
      (side_score cb il bl (Finset.insert_subset uv.1 (Finset.singleton_subset_iff.mpr uv.2.1))
        (Finset.insert_nonempty _ _)) right fixed single
    rw [leaves ind] at total
    omega

theorem both_edge (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (r : Wing G S t s y E C) (st : G.Adj s t) : False := by
  obtain ⟨layout, dis, _, _, _, _, cy, ym, sy, ty, _⟩ := both_layout h l r
  obtain ⟨_, _, _, _, L, u, v, left, il, bl, ns, cb, su, uv, apartL⟩ := wing_side h l
  obtain ⟨_, _, _, _, M, c, d, right, im, cm, nt, cc, tc, cd, apartR⟩ :=
    wing_side (badQ_swap h) r
  have total := both_alpha h l r
  have dl : (S \ A) \ {s} = B ∪ L := by rw [left]; grind
  have dr : (S \ E) \ {t} = C ∪ M := by rw [right]; grind
  rw [dl, dr] at total
  have asub := (part_split l.part).1
  have esub := (part_split r.part).1
  have inside : C ∪ M ⊆ A := by
    rw [← dr]
    intro x hx
    have xm := (Finset.mem_sdiff.mp hx).1
    have out := Finset.disjoint_right.mp dis xm
    exact by grind
  have split : S \ {s,t} = (B ∪ L) ∪ (C ∪ M) ∪ (A ∩ E) := by
    rw [← dl, ← dr]
    have ta := l.ht
    have se := r.ht
    ext x
    grind
  exact score_rows h st sy ty su tc uv cd ym cb cc cy il im bl cm split
    (apart_subset_right (apart_symm apartL) inside)
    (apart_union_left.mpr ⟨apart_subset_right (apart_symm apartL) Finset.inter_subset_left,
      apart_subset_right (apart_symm apartR) Finset.inter_subset_right⟩) total

end FoolsSolitaire
