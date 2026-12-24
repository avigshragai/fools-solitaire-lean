module

public import LeanPractice.FoolsSolitaire.Leaf.Repair

/-! # Two large components beside sibling leaves -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S D : Finset V} {x y s c d e z : V}

private theorem sibling_openings (lx : LeafAt G S x s) (ly : LeafAt G S y s)
    (xy : x ≠ y) (sc : G.Adj s c) (cd : G.Adj c d) (se : G.Adj s e) (ez : G.Adj e z)
    (hc : c ∈ S \ {x, s, y}) (hd : d ∈ S \ {x, s, y})
    (he : e ∈ S \ {x, s, y}) (hz : z ∈ S \ {x, s, y})
    (ce : c ≠ e) (de : d ≠ e) (cz : c ≠ z) :
    Reach G S {x} {e, s, d, y} ∧ Reach G S {x, y} {y, s, z, e, c} := by
  obtain ⟨hx, hs, xs⟩ := lx.1
  obtain ⟨hy, _, ys⟩ := ly.1
  have := xs.ne
  have := ys.ne
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc hd he hz
  have a : Step G S {x} {y, s} :=
    opening_step ys xs.symm hy hs (by grind) (by grind) (by grind) (by simp)
      (by ext; simp [jump])
  have b : Step G S {y, s} {d, c, y} :=
    opening_step cd.symm sc.symm hd.1 hc.1 a.wellFormed.2 (by grind) (by grind) (by simp)
      (by ext; simp [jump]; grind)
  have i : Step G S {d, c, y} {e, s, d, y} :=
    opening_step se.symm sc he.1 hs b.wellFormed.2 (by grind) (by grind) (by simp)
      (by have := cd.ne; ext; simp [jump]; grind)
  have p : Step G S {x, y} {c, s, x} :=
    opening_step sc.symm ys.symm hc.1 hs (by grind) (by grind) (by grind) (by simp)
      (by ext; simp [jump]; grind)
  have q : Step G S {c, s, x} {z, e, c, x} :=
    opening_step ez.symm se.symm hz.1 he.1 p.wellFormed.2 (by grind) (by grind) (by simp)
      (by ext; simp [jump]; grind)
  have ii : Step G S {z, e, c, x} {y, s, z, e, c} :=
    opening_step ys xs.symm hy hs q.wellFormed.2 (by grind) (by grind) (by simp)
      (by ext; simp [jump]; grind)
  exact ⟨(a.reach.tail b).tail i, (p.reach.tail q).tail ii⟩

private theorem sibling_single (G : SimpleGraph V) (x : V) :
    Earn G {x} ∅ 2 ∧ alpha G {x} = 1 := by
  have ind : Independent G {x} {x} := by simp [Independent]
  constructor
  · simpa [pegs] using earn_fixed (G := G) (D := {x}) (H := ∅)
      (Finset.empty_subset _) (by simpa [pegs] using ind)
  · exact le_antisymm (alpha_le fun _ hi => by simpa using Finset.card_le_card hi.1)
      (by simpa using ind.card_le_alpha)

theorem leaf_sibling_two (bad : BadP G S x y) (lx : LeafAt G S x s)
    (ly : LeafAt G S y s) (two : (parts G (S \ {x, s, y})).card = 2)
    (big : ∀ A ∈ parts G (S \ {x, s, y}), 2 ≤ A.card) : False := by
  let D := S \ {x, s, y}
  have xy := bad.ne
  have xs := lx.1.2.2.ne
  have ys := ly.1.2.2.ne
  have hy := bad.hy
  have hx := bad.hx
  have ly' : LeafAt G (S \ {x}) y s :=
    ⟨⟨by grind, by have := lx.1.2.1; grind, ly.1.2.2⟩,
      fun v hv => ly.2 v (Finset.mem_sdiff.mp hv).1⟩
  have root : RootedAt G s D := by
    have eq : D = (S \ {x}) \ {y, s} := by ext; grind
    rw [eq]
    exact (leaf_layout (leaf_delete_connected bad.conn lx) ly').1
  obtain ⟨A, B, ne, eq⟩ := Finset.card_eq_two.mp two
  have ha : A ∈ parts G D := by rw [show parts G D = _ from eq]; simp
  have hb : B ∈ parts G D := by rw [show parts G D = _ from eq]; simp
  have sep : Apart G A B := parts_separated G D A ha B hb ne
  have board : D = A ∪ B := by
    have h := carrier_parts G D
    rw [show parts G D = _ from eq] at h
    simpa [carrier] using h.symm
  obtain ⟨c, d, sc, ca, da, cd⟩ := rooted_pair root ha (big A ha)
  obtain ⟨e, z, se, eb, zb, ez⟩ := rooted_pair root hb (big B hb)
  obtain ⟨ac, sa, _⟩ := mem_parts_iff.mp ha
  obtain ⟨bc, sb, _⟩ := mem_parts_iff.mp hb
  have dis := Finset.disjoint_left.mp sep.1
  obtain ⟨first, second⟩ := sibling_openings lx ly xy sc cd se ez
    (sa ca) (sa da) (sb eb) (sb zb) (fun h => dis ca (h.symm ▸ eb))
    (fun h => dis da (h.symm ▸ eb)) (fun h => dis ca (h.symm ▸ zb))
  have sub : D ⊆ S := Finset.sdiff_subset
  have out : x ∉ D := by simp [D]
  have pa := (below_piece bad.below ac (sa.trans sub) hx (fun h => out (sa h)) (big A ha)).1
  have pb := (below_piece bad.below bc (sb.trans sub) hx (fun h => out (sb h)) (big B hb)).1
  have left : Covers G A {d} {c} :=
    covers_opt ac (Finset.singleton_subset_iff.mpr da) (Finset.singleton_subset_iff.mpr ca)
      (by simp) (by simp) (letters_edge ac pa ⟨da, ca, cd.symm⟩).1
  have right : Covers G B {e} {e, z} :=
    covers_opt bc (Finset.singleton_subset_iff.mpr eb)
      (Finset.insert_subset eb (Finset.singleton_subset_iff.mpr zb))
      (by simp) (by simp) (letters_edge bc pb ⟨eb, zb, ez⟩).2.1
  have both : Covers G D ({d} ∪ {e}) ({c} ∪ {e, z}) := by
    rw [board]
    exact covers_apart left right sep
  have xd : Apart G {x} D := apart_subset_right (leaf_layout bad.conn lx).2.1 (by grind)
  have yd : Apart G {y} D := apart_subset_right (leaf_layout bad.conn ly).2.1 (by grind)
  have count : alpha G S = 2 + alpha G D := by
    have split : S \ {x, s} = {y} ∪ D := by ext; grind
    rw [alpha_leaf_exchange lx, split, alpha_apart yd, (sibling_single G y).2]
    omega
  obtain ⟨_, _, a, b, total⟩ := both
  have keep := (sibling_single G x).1
  have small : {x} ∪ D ⊆ S := by grind
  have h₁ := earn_after first small (by ext; grind) (by grind) (earn_apart keep a xd)
  have h₂ := earn_after second small (by ext; grind) (by grind) (earn_apart keep b xd)
  exact bad.fail ⟨hx, hy, xy, by omega⟩

end FoolsSolitaire
