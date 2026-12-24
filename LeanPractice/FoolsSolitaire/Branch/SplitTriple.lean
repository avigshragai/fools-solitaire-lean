module

public import LeanPractice.FoolsSolitaire.Branch.Tools

/-! # Returns through three large components at a branch vertex -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B A D E L : Finset V} {x c p q u v l : V}

private theorem triple_opening (hx : x ∉ B) (hc : c ∈ B) (xc : G.Adj x c)
    (cp : G.Adj c p) (pq : G.Adj p q) (cu : G.Adj c u) (uv : G.Adj u v)
    (cl : G.Adj c l) (hp : p ∈ B \ {c}) (hq : q ∈ B \ {c})
    (hu : u ∈ B \ {c}) (hv : v ∈ B \ {c}) (hl : l ∈ B \ {c})
    (pu : p ≠ u) (pv : p ≠ v) (pl : p ≠ l) (qu : q ≠ u) (qv : q ≠ v)
    (ql : q ≠ l) (ul : u ≠ l) (vl : v ≠ l) :
    Reach G (insert x B) {x} {x, c, q, u, v, l} := by
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hp hq hu hv hl
  have := pq.ne
  have a : Step G (insert x B) {x} {p, c} :=
    opening_step cp.symm xc.symm (by grind) (by grind) (by simp) (by grind) (by grind)
      (by simp) (by ext; simp [jump])
  have b : Step G (insert x B) {p, c} {v, u, p} :=
    opening_step uv.symm cu.symm (by grind) (by grind) a.wellFormed.2 (by grind) (by grind)
      (by simp) (by ext; simp [jump]; grind)
  have d : Step G (insert x B) {v, u, p} {l, c, v, u} :=
    opening_step cl.symm cp (by grind) (by grind) b.wellFormed.2 (by grind) (by grind)
      (by simp) (by ext; simp [jump]; grind)
  have e : Step G (insert x B) {l, c, v, u} {q, p, l, v, u} :=
    opening_step pq.symm cp.symm (by grind) (by grind) d.wellFormed.2 (by grind) (by grind)
      (by simp) (by ext; simp [jump]; grind)
  have last : Step G (insert x B) {q, p, l, v, u} {x, c, q, u, v, l} :=
    opening_step xc cp (by simp) (by grind) e.wellFormed.2 (by grind) (by grind)
      (by simp) (by ext; simp [jump]; grind)
  exact (((a.reach.tail b).tail d).tail e).tail last

private theorem triple_play (hx : x ∉ B) (hc : c ∈ B) (xc : G.Adj x c)
    (split : B \ {c} = A ∪ D ∪ E ∪ L) (ad : Apart G A D) (ae : Apart G A E)
    (de : Apart G D E) (rest : Apart G (A ∪ D ∪ E) L) (ind : Independent G L L)
    (ca : Connected G A) (cd : Connected G D) (ce : Connected G E)
    (cp : G.Adj c p) (pq : Edge G A p q) (cu : G.Adj c u) (uv : Edge G D u v)
    (cl : G.Adj c l) (hl : l ∈ E) :
    ∃ k, Return G B x c k ∧
      2 * f G A {q} + 2 * f G D {u, v} + 2 * f G E {l} + 2 * L.card ≤ 2 * k := by
  obtain ⟨hp, hq, edgeA⟩ := pq
  obtain ⟨hu, hv, edgeD⟩ := uv
  have sa : A ⊆ B \ {c} := by rw [split]; grind
  have sd : D ⊆ B \ {c} := by rw [split]; grind
  have se : E ⊆ B \ {c} := by rw [split]; grind
  have pd := Finset.disjoint_left.mp ad.1 hp
  have qd := Finset.disjoint_left.mp ad.1 hq
  have pe := Finset.disjoint_left.mp ae.1 hp
  have qe := Finset.disjoint_left.mp ae.1 hq
  have ue := Finset.disjoint_left.mp de.1 hu
  have ve := Finset.disjoint_left.mp de.1 hv
  have play := triple_opening hx hc xc cp edgeA cu edgeD cl (sa hp) (sa hq)
    (sd hu) (sd hv) (se hl) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  have left := earn_opt ca (Finset.singleton_subset_iff.mpr hq) (.inl (by simp))
  have middle := earn_opt cd (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
    (.inl (by simp))
  have right := earn_opt ce (Finset.singleton_subset_iff.mpr hl) (.inl (by simp))
  have fixed : Earn G L ∅ (2 * L.card) := by
    simpa [pegs] using earn_fixed (G := G) (D := L) (H := ∅) (Finset.empty_subset _)
      (by simpa [pegs] using ind)
  have finish := earn_apart (earn_apart (earn_apart left middle ad) right
    (apart_union_left.mpr ⟨ae, de⟩)) fixed rest
  apply return_after hx hc play (by simp) (by simp)
  have holes : ({x, c, q, u, v, l} : Finset V) ∩ (B \ {c}) =
      {q} ∪ {u, v} ∪ {l} ∪ ∅ := by
    have := sa hq
    have := sd hu
    have := sd hv
    have := se hl
    ext
    grind
  rw [holes, split]
  exact finish

theorem split_triple_return (B : Finset V) (conn : Connected G B) (ih : Below G B)
    (hc : c ∈ B) (hx : x ∉ B) (xc : G.Adj x c)
    (count : (largeParts G (B \ {c})).card = 3) :
    ∃ k, Return G B x c k ∧ alpha G (B \ {c}) ≤ 2 * k := by
  have root : RootedAt G c (B \ {c}) := by
    refine ⟨by simp, ?_⟩
    rwa [show insert c (B \ {c}) = B by ext; grind]
  obtain ⟨A, ha⟩ := Finset.card_pos.mp
    (show 0 < (largeParts G (B \ {c})).card by omega)
  obtain ⟨ea, sa, ra, ka⟩ := large_peel root ha
  obtain ⟨D, E, L, u, v, l, m, hd, he, _, cu, uv, cl, lm, _, splitDE,
    de, dl, el, _, ind⟩ := large_two ra (by rw [ka, Finset.card_erase_of_mem ha, count])
  obtain ⟨p, q, cp, pq⟩ := rooted_pair root (mem_largeParts.mp ha).1 (mem_largeParts.mp ha).2
  have piece {T : Finset V} (big : T ∈ largeParts G (B \ {c})) :
      Connected G T ∧ PairBound G T := by
    obtain ⟨part, size⟩ := mem_largeParts.mp big
    obtain ⟨ct, sub⟩ := mem_parts_iff.mp part
    exact ⟨ct, (below_piece ih ct (sub.1.trans Finset.sdiff_subset) hc
      (fun h => root.1 (sub.1 h)) size).1⟩
  rw [ka, Finset.mem_erase] at hd he
  obtain ⟨ca, pa⟩ := piece ha
  obtain ⟨cd, pd⟩ := piece hd.2
  obtain ⟨ce, pe⟩ := piece he.2
  rw [splitDE, apart_union_right, apart_union_right] at sa
  have rest := apart_union_left.mpr ⟨apart_union_left.mpr ⟨sa.2, dl⟩, el⟩
  have split : B \ {c} = A ∪ D ∪ E ∪ L := ea.trans (by rw [splitDE, ← Finset.union_assoc,
    ← Finset.union_assoc])
  obtain ⟨i, ri, li⟩ := triple_play hx hc xc split sa.1.1 sa.1.2 de rest ind
    ca cd ce cp pq cu uv cl lm.1
  rw [split, alpha_apart rest, alpha_apart (apart_union_left.mpr ⟨sa.1.2, de⟩),
    alpha_apart sa.1.1]
  have rotate : A ∪ D ∪ E = D ∪ E ∪ A := by rw [Finset.union_assoc, Finset.union_comm A]
  rw [rotate] at split rest
  obtain ⟨j, rj, lj⟩ := triple_play hx hc xc split de (apart_symm sa.1.1)
    (apart_symm sa.1.2) rest ind cd ce ca cu uv cl lm cp pq.1
  have boundA := (letters_edge ca pa pq).1
  have boundD := (letters_edge cd pd uv).2.2
  have boundE := (letters_edge ce pe lm).2.1
  have boundL := alpha_le (G := G) (S := L) (fun _ h => Finset.card_le_card h.1)
  rcases le_total i j with h | h
  · exact ⟨j, rj, by omega⟩
  · exact ⟨i, ri, by omega⟩

end FoolsSolitaire
