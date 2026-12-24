module

public import LeanPractice.FoolsSolitaire.Bridges.Bonus

/-! # Nonadjacent openings with one large unmarked part -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B L : Finset V} {x y z w c t : V}

-- The extra holes E are untouched by both jumps.
private theorem cross_open {p q r : V} {E : Finset V}
    (hx : x ∈ S) (hp : p ∈ S \ {x}) (hq : q ∈ S \ {x}) (hr : r ∈ S \ {x})
    (pq : G.Adj p q) (xq : G.Adj x q) (xr : G.Adj x r)
    (rp : r ≠ p) (rq : r ≠ q) (sub : E ⊆ S \ {x})
    (pe : p ∉ E) (qe : q ∉ E) (re : r ∉ E) :
    Reach G S (insert x E) (insert x (insert p (insert r E))) := by
  have first : Step G S (insert x E) (insert p (insert q E)) :=
    opening_step pq xq.symm (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1
      (by grind) (by grind) (by grind) (by simp) (by unfold jump; grind)
  exact first.reach.tail (opening_step xr.symm xq (Finset.mem_sdiff.mp hr).1 hx
    first.reach.wellFormed.2 (by grind) (by grind) (by simp) (by unfold jump; grind))

private theorem row_score {H J : Finset V} {b : V} (ctx : BridgeCase G S x y A)
    (split : off S x A = B ∪ L) (big : B ∈ largeParts G (off S x A))
    (sep : Apart G B L) (ind : Independent G L L)
    (sub : J ⊆ A) (holes : J.Nonempty) (hb : b ∈ B)
    (play : Reach G S H (insert x (J ∪ {b}))) :
    2 * f G A J + (2 * f G B {b} + 2 * L.card) ≤ 2 * f G S H := by
  obtain ⟨board, apart, _⟩ := bridge_layout ctx
  rw [split] at board apart
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  have left := earn_opt (mem_parts_iff.mp ctx.part).1 sub (.inl holes)
  have right := earn_opt (mem_parts_iff.mp (mem_largeParts.mp big).1).1
    (Finset.singleton_subset_iff.mpr hb) (.inl (Finset.singleton_nonempty b))
  have total := earn_apart left (earn_apart right fixed sep) apart
  rw [Finset.union_empty, ← board] at total
  have inside : J ∪ {b} ⊆ S \ {x} := by rw [board]; grind
  exact earn_after play Finset.sdiff_subset (by grind) (by grind) total

private theorem row_pair {u v b d : V} (ctx : BridgeCase G S x y A)
    (split : off S x A = B ∪ L) (big : B ∈ largeParts G (off S x A))
    (sep : Apart G B L) (ind : Independent G L L)
    (hu : u ∈ A) (hv : v ∈ A) (ne : u ≠ v) (hb : b ∈ B) (hd : d ∈ B)
    (first : Reach G S {x} {x, u, b}) (second : Reach G S {x, y} {x, u, v, d}) :
    alpha G A + f G B {b} + f G B {d} + 2 * L.card ≤ f G S {x} + f G S {x, y} := by
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp ctx.part
  have ih := below_piece ctx.bad.below conn (sub.trans Finset.sdiff_subset)
    ctx.bad.hx (by grind) (Finset.one_lt_card.mpr ⟨u, hu, v, hv, ne⟩)
  have pair := (pairBound_apply ih.1 hu hv ne).2.2.2
  have one := row_score (J := {u}) ctx split big sep ind (by simp [hu]) (by simp) hb
    (by simpa using first)
  have two := row_score (J := {u, v}) ctx split big sep ind (by grind) (by simp) hd
    (by simpa using second)
  omega

theorem nonadjacent_repeat (ctx : BridgeCase G S x y A)
    (split : off S x A = B ∪ L) (big : B ∈ largeParts G (off S x A))
    (sep : Apart G B L) (ind : Independent G L L) (budget : EdgeBudget G S x B c t)
    (hz : z ∈ A) (xz : G.Adj x z) (zy : z ≠ y)
    (hw : w ∈ A) (wz : G.Adj w z) (wy : w ≠ y) :
    alpha G A + 2 * f G B {c} + 2 * L.card ≤ f G S {x} + f G S {x, y} ∧
    alpha G A + 2 * f G B {t} + 2 * L.card ≤ f G S {x} + f G S {x, y} := by
  obtain ⟨xc, ⟨hc, ht, ct⟩, _⟩ := budget
  have sa := (mem_parts_iff.mp ctx.part).2.1
  have sb := (mem_parts_iff.mp (mem_largeParts.mp big).1).2.1
  have dis := fun {a b} (ha : a ∈ A) (hb : b ∈ B) (e : b = a) =>
    (Finset.mem_sdiff.mp (sb hb)).2 (e.symm ▸ ha)
  have bs : B ⊆ S \ {x} := sb.trans Finset.sdiff_subset
  have ey := Finset.singleton_subset_iff.mpr (sa ctx.mark)
  have cy : c ≠ y := dis ctx.mark hc
  have ty : t ≠ y := dis ctx.mark ht
  have cz := dis hz hc
  have cw := dis hw hc
  have wzx {E : Finset V} := cross_open (E := E) ctx.bad.hx (sa hw) (sa hz) (bs hc) wz xz xc cw cz
  have tcx {E : Finset V} := cross_open (E := E) ctx.bad.hx (bs ht) (bs hc) (sa hz) ct.symm xc xz
    (Ne.symm (dis hz ht)) (Ne.symm cz)
  constructor
  · have bound := row_pair ctx split big sep ind hw ctx.mark wy hc hc
      (by simpa using wzx (E := ∅) (by simp) (by simp) (by simp) (by simp))
      (by rw [show ({x, w, y, c} : Finset V) = {x, w, c, y} by
            ext i
            simp [or_comm, or_left_comm]]
          exact wzx ey (by simp [wy]) (by simp [zy]) (by simp [cy]))
    omega
  · have bound := row_pair ctx split big sep ind hz ctx.mark zy ht ht
      (by rw [show ({x, z, t} : Finset V) = {x, t, z} by
            ext i
            simp [or_comm]]
          exact tcx (E := ∅) (by simp) (by simp) (by simp) (by simp))
      (by rw [show ({x, z, y, t} : Finset V) = {x, t, z, y} by
            ext i
            simp [or_comm, or_left_comm]]
          exact tcx ey (by simp [ty]) (by simp [cy]) (by simp [zy]))
    omega

theorem nonadjacent_mixed (ctx : BridgeCase G S x y A)
    (split : off S x A = B ∪ L) (big : B ∈ largeParts G (off S x A))
    (sep : Apart G B L) (ind : Independent G L L) (budget : EdgeBudget G S x B c t)
    (hz : z ∈ A) (xz : G.Adj x z) (zy : z ≠ y) (adj : G.Adj z y) :
    alpha G A + f G B {c} + f G B {t} + 2 * L.card ≤ f G S {x} + f G S {x, y} := by
  obtain ⟨xc, ⟨hc, ht, ct⟩, _⟩ := budget
  have sa := (mem_parts_iff.mp ctx.part).2.1
  have sb := (mem_parts_iff.mp (mem_largeParts.mp big).1).2.1
  have dis := fun {a b} (ha : a ∈ A) (hb : b ∈ B) (e : b = a) =>
    (Finset.mem_sdiff.mp (sb hb)).2 (e.symm ▸ ha)
  have bs : B ⊆ S \ {x} := sb.trans Finset.sdiff_subset
  have ey := Finset.singleton_subset_iff.mpr (sa ctx.mark)
  have cy : c ≠ y := dis ctx.mark hc
  have ty : t ≠ y := dis ctx.mark ht
  have cz := dis hz hc
  apply row_pair ctx split big sep ind ctx.mark hz zy.symm hc ht
  · simpa using cross_open (E := ∅) ctx.bad.hx (sa ctx.mark) (sa hz) (bs hc)
      adj.symm xz xc cy cz (by simp) (by simp) (by simp) (by simp)
  · rw [show ({x, y, z, t} : Finset V) = {x, t, z, y} by
            ext i
            simp [or_comm, or_left_comm]]
    exact cross_open ctx.bad.hx (bs ht) (bs hc) (sa hz) ct.symm xc xz
        (Ne.symm (dis hz ht)) (Ne.symm cz) ey (by simp [ty]) (by simp [cy]) (by simp [zy])

end FoolsSolitaire
