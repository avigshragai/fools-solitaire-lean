module

public import LeanPractice.FoolsSolitaire.Cycle.Detached

/-! # Detached openings through a contact other than the marked vertex -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A Y : Finset V} {x y a b d w t u v : V}

variable (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
  (out : y ∉ A) (part : Y ∈ parts G (S \ {d})) (hy : y ∈ Y)
  (ht : t ∈ A) (dt : G.Adj d t) (tw : t ≠ w)
  (du : G.Adj d u) (edge : Edge G Y u v) (uy : u ≠ y) (near : Near G A w t)

include bad arm out part hy ht dt tw du edge uy near

private theorem detached_contact_rows
    (cases : v = y ∨ v ≠ y ∧ (largeParts G (off S d A \ Y)).card = 1) : False := by
  obtain ⟨_, ay, _, _, ry, rd, ca, cy, _⟩ := detached_layout bad arm out part hy
  obtain ⟨hu, hv, uv⟩ := edge
  have hw := arm.wA
  have dw := arm.dw.ne
  have yd : y ≠ d := fun e => ry.1 (e ▸ hy)
  have yw : y ≠ w := fun e => out (e.symm ▸ hw)
  obtain ⟨first, second⟩ := pick_open arm bad.hy bad.ne.symm
    (by rcases arm.choice with h | h <;> grind)
    (by rcases arm.choice with h | h <;> grind)
  have sa : A ⊆ S := (part_split arm.part).1.trans Finset.sdiff_subset
  have sy : Y ⊆ S := (part_split part).1.trans Finset.sdiff_subset
  have pa := (below_piece bad.below ca sa bad.hy out
    (Finset.one_lt_card.mpr ⟨t, ht, w, hw, tw⟩)).1
  have py := (below_piece bad.below cy sy arm.hd ry.1
    (Finset.one_lt_card.mpr ⟨u, hu, v, hv, uv.ne⟩)).1
  have ua : u ∉ A := fun h => Finset.disjoint_left.mp ay.1 h hu
  have va : v ∉ A := fun h => Finset.disjoint_left.mp ay.1 h hv
  have vd : v ≠ d := fun e => ry.1 (e ▸ hv)
  have ud := du.symm.ne
  have un := uv.ne
  -- After bax the only holes in I are d and w, even when t = x.
  have i : Reach G S {x} {v,u,w} :=
    first.tail (opening_step uv.symm du.symm (sy hv) (sy hu) first.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  have j : Reach G S {x} {d,t,v,u} :=
    i.tail (opening_step dt.symm arm.dw (sa ht) arm.hd i.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  by_cases one : (largeParts G (off S d A \ Y)).card = 1
  swap
  · -- Row 5
    have eq := cases.resolve_right (fun h => one h.2)
    subst v
    exact detached_group bad arm out part hy one
      (covers_swap (near_cover ca pa hw ht tw.symm near))
      (covers_swap (covers_pair cy (pairBound_apply py hy hu uy.symm)))
      (by convert j using 1; ext; simp; grind) (by simpa using second)
  obtain ⟨B, L, c, q, big, dc, ⟨hc, hq, cq⟩, _, rest, bl, _, ind⟩ := large_one rd one
  obtain ⟨pb, size⟩ := mem_largeParts.mp big
  obtain ⟨cb, sub, _⟩ := mem_parts_iff.mp pb
  have bs : B ⊆ S := sub.trans (by unfold off; grind)
  have pair := (below_piece bad.below cb bs arm.hd (fun h => rd.1 (sub h)) size).1
  have cm := sub hc
  have qm := sub hq
  simp only [off, Finset.mem_sdiff, Finset.mem_singleton] at cm qm
  have qc := cq.symm.ne
  have k : Reach G S {x} {q,c,t,v,u} :=
    j.tail (opening_step cq.symm dc.symm (bs hq) (bs hc) j.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  have finalI : Reach G S {x} (insert d ({w,t} ∪ {v} ∪ {q,c})) :=
    k.tail (opening_step arm.dw.symm du arm.hw arm.hd k.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  have coverA := covers_swap (covers_pair ca (pairBound_apply pa hw ht tw.symm))
  by_cases vy : v = y
  · -- Row 6
    subst v
    have ii : Reach G S {x,y} {q,c,w,y} :=
      second.tail (opening_step cq.symm dc.symm (bs hq) (bs hc) second.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    refine detached_extra bad arm out part hy rest bl ind coverA
      (covers_pair cy (pairBound_apply py hy hu uy.symm))
      (covers_swap (covers_pair cb (pairBound_apply pair hq hc qc))) finalI ?_
    exact ii.tail (opening_step du.symm dc (sy hu) arm.hd ii.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  -- Row 7
  have ii : Reach G S {x,y} {v,u,w,y} :=
    second.tail (opening_step uv.symm du.symm (sy hv) (sy hu) second.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  have coverB : Covers G B {q,c} {c} := by
    rw [Finset.pair_comm q c]
    exact covers_swap (covers_pair cb (pairBound_apply pair hc hq cq.ne))
  refine detached_extra bad arm out part hy rest bl ind coverA
    (covers_pair cy (pairBound_apply py hv hy vy)) coverB finalI ?_
  exact ii.tail (opening_step dc.symm du (bs hc) arm.hd ii.wellFormed.2
    (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))

theorem detached_neighbor (vy : v = y) : False :=
  detached_contact_rows bad arm out part hy ht dt tw du edge uy near (.inl vy)

theorem detached_far_extra (vy : v ≠ y)
    (one : (largeParts G (off S d A \ Y)).card = 1) : False :=
  detached_contact_rows bad arm out part hy ht dt tw du edge uy near
    (.inr ⟨vy, one⟩)

end FoolsSolitaire
