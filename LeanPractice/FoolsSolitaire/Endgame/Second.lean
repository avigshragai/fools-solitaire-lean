module

public import LeanPractice.FoolsSolitaire.Bridges.Adjacent

/-! # The second game on two nonsingleton sides -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B D : Finset V} {x y c t u v : V}

private theorem marked_root (ca : Connected G A) (hy : y ∈ A) :
    RootedAt G y (A \ {y}) := by
  have eq : insert y (A \ {y}) = A := by grind
  exact ⟨by simp, by rwa [eq]⟩

theorem two_sides_grouped (h : TwoSides G S x y A B c) (_size : 2 ≤ A.card)
    (count : (largeParts G (A \ {y})).card ≠ 1) :
    alpha G (A \ {y}) + alpha G B ≤ 2 * f G S {x, y} := by
  obtain ⟨split, sep, ca, _, ra, rb, _, _, _, _, onlyA, _, conn, leaf, size, lt⟩ :=
    two_sides_layout h
  have hx := h.ctx.bad.hx
  have hy := h.ctx.mark
  have yb := Finset.disjoint_left.mp sep.1 hy
  have xy := h.xy.ne
  have xa := ra.1
  have xb := rb.1
  have apart : Apart G (insert x B) (A \ {y}) := by
    refine ⟨Finset.disjoint_insert_left.mpr ⟨by grind, sep.1.symm.mono_right
      Finset.sdiff_subset⟩, ?_⟩
    intro p hp q hq e
    obtain ⟨hqA, ne⟩ := Finset.mem_sdiff.mp hq
    rcases Finset.mem_insert.mp hp with rfl | hb
    · exact ne (Finset.mem_singleton.mpr (onlyA q hqA e))
    · exact sep.2 q hqA p hb e.symm
  have board : insert y (insert x B ∪ (A \ {y})) = S := by
    ext z
    have := Finset.ext_iff.mp split z
    grind
  have bs := (mem_parts_iff.mp (mem_largeParts.mp h.big).1).2.1
  have ih := h.ctx.bad.below (insert x B)
    (Finset.insert_subset hx (bs.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
    conn size lt
  have bound := ih.2.2.2.1 x c leaf
  rw [show insert x B \ {x} = B by grind] at bound
  have earn := earn_opt (H := {x}) conn (by simp [WellFormed]) (.inl (by simp))
  have play : Reach G S {x, y} {x, y} :=
    .refl (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr h.ctx.bad.hy))
  have total := rooted_batch_finish h.ctx.bad.below (marked_root ca hy) count apart
    (by grind) earn play (by rw [board]) (by rw [board]; have := h.ctx.bad.hy; grind)
    (by rw [board]; simp)
  omega

private theorem edge_cover (conn : Connected G D) (pair : PairBound G D)
    (e : Edge G D u v) : Covers G D {v} {u, v} :=
  covers_opt conn (Finset.singleton_subset_iff.mpr e.2.1)
    (Finset.insert_subset e.1 (Finset.singleton_subset_iff.mpr e.2.1))
    (by simp) (by simp) (letters_edge conn pair e).2.2

private theorem second_openings (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y)
    (xc : G.Adj x c) (yu : G.Adj y u) (ct : Edge G B c t) (uv : Edge G D u v)
    (sub : D ∪ B ⊆ S \ {x, y}) (dis : Disjoint D B) :
    Reach G S {x, y} {x, y, v, c, t} ∧ Reach G S {x, y} {x, y, u, v, t} := by
  obtain ⟨hc, ht, ec⟩ := ct
  obtain ⟨hu, hv, eu⟩ := uv
  have uc := Finset.disjoint_left.mp dis hu
  have vc := Finset.disjoint_left.mp dis hv
  have msu := sub (Finset.mem_union_left _ hu)
  have msv := sub (Finset.mem_union_left _ hv)
  have msc := sub (Finset.mem_union_right _ hc)
  have mst := sub (Finset.mem_union_right _ ht)
  have first : Step G S {x, y} {t, c, y} :=
    opening_step ec.symm xc.symm (by grind) (by grind) (by grind)
      (by grind) (by grind) (by simp) (by unfold jump; grind)
  have both : Reach G S {x, y} {v, u, t, c} :=
    first.reach.tail (opening_step eu.symm yu.symm (by grind) (by grind)
      first.reach.wellFormed.2 (by grind) (by grind) (by simp) (by unfold jump; grind))
  exact ⟨both.tail (opening_step xy yu hx hy both.wellFormed.2
      (by grind) (by grind) (by simp) (by unfold jump; grind)),
    both.tail (opening_step xy.symm xc hy hx both.wellFormed.2
      (by grind) (by grind) (by simp) (by unfold jump; grind))⟩

theorem two_sides_one (h : TwoSides G S x y A B c) (_size : 2 ≤ A.card)
    (count : (largeParts G (A \ {y})).card = 1) :
    alpha G (A \ {y}) + alpha G B ≤ 2 * f G S {x, y} := by
  obtain ⟨split, sep, ca, cb, ra, rb, size, _⟩ := two_sides_layout h
  obtain ⟨D, L, u, v, big, yu, uv, _, eq, dl, _, ind⟩ :=
    large_one (marked_root ca h.ctx.mark) count
  obtain ⟨part, ds⟩ := mem_largeParts.mp big
  obtain ⟨cd, sub, _⟩ := mem_parts_iff.mp part
  obtain ⟨t, ht, adj⟩ := connected_neighbor cb size h.cb
  have ct : Edge G B c t := ⟨h.cb, ht, adj⟩
  have yb := Finset.disjoint_left.mp sep.1 h.ctx.mark
  have board : S \ {x, y} = (A \ {y}) ∪ B := by
    ext z
    have := Finset.ext_iff.mp split z
    grind
  have apart := apart_subset_left sep (show A \ {y} ⊆ A from Finset.sdiff_subset)
  have small : D ∪ B ⊆ S \ {x, y} := by rw [board]; grind
  obtain ⟨left, right⟩ := second_openings h.ctx.bad.hx h.ctx.bad.hy h.xy h.xc yu ct uv
    small (apart.1.mono_left sub)
  have inside : D ∪ B ⊆ S := small.trans Finset.sdiff_subset
  have ihD := below_piece h.ctx.bad.below cd (Finset.subset_union_left.trans inside)
    h.ctx.bad.hx (fun mem => (Finset.mem_sdiff.mp (small (Finset.mem_union_left _ mem))).2
      (by simp)) ds
  have ihB := below_piece h.ctx.bad.below cb (Finset.subset_union_right.trans inside)
    h.ctx.bad.hx rb.1 size
  have fixed : Covers G L ∅ ∅ := by
    have keep : Independent G L (pegs L ∅) := by simpa [pegs] using ind
    refine covers_fixed (Finset.empty_subset _) (Finset.empty_subset _) keep keep ?_
    obtain ⟨I, hi, card⟩ := alpha_attained G L
    have := Finset.card_le_card hi.1
    simp only [pegs, Finset.sdiff_empty]
    omega
  have first := covers_apart (edge_cover cd ihD.1 uv) fixed dl
  rw [Finset.union_empty, Finset.union_empty, ← eq] at first
  have cover := covers_apart first (covers_swap (edge_cover cb ihB.1 ct)) apart
  have hu := uv.1
  have hv := uv.2.1
  have hc := h.cb
  have total := covers_after left right (show (A \ {y}) ∪ B ⊆ S by grind)
    (by grind) (by grind) (by grind) (by grind) cover
  rw [alpha_apart apart] at total
  omega

end FoolsSolitaire
