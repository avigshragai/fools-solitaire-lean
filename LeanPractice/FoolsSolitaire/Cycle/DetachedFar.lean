module

public import LeanPractice.FoolsSolitaire.Cycle.Detached

/-! # Detached contact pairs avoiding the marked vertex, §5.5 rows 8–9 -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A Y : Finset V} {x y a b d w t u v : V}

theorem detached_far_group (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
    (out : y ∉ A) (part : Y ∈ parts G (S \ {d})) (hy : y ∈ Y)
    (ht : t ∈ A) (dt : G.Adj d t) (tw : t ≠ w)
    (du : G.Adj d u) (edge : Edge G Y u v) (uy : u ≠ y) (vy : v ≠ y)
    (count : (largeParts G (off S d A \ Y)).card ≠ 1) : False := by
  obtain ⟨_, ay, _, _, ry, _, ca, cy, _⟩ := detached_layout bad arm out part hy
  obtain ⟨hu, hv, uv⟩ := edge
  have hw := arm.wA
  have yd : y ≠ d := fun e => ry.1 (e ▸ hy)
  have yw : y ≠ w := fun e => out (e.symm ▸ hw)
  obtain ⟨first, second⟩ := pick_open arm bad.hy bad.ne.symm
    (by rcases arm.choice with h | h <;> grind)
    (by rcases arm.choice with h | h <;> grind)
  have sa : A ⊆ S := (part_split arm.part).1.trans Finset.sdiff_subset
  have sy : Y ⊆ S := (part_split part).1.trans Finset.sdiff_subset
  have pa := (below_piece bad.below ca sa bad.hy out
    (Finset.one_lt_card.mpr ⟨t, ht, w, hw, tw⟩)).1
  have iy := below_piece bad.below cy sy arm.hd ry.1
    (Finset.one_lt_card.mpr ⟨u, hu, v, hv, uv.ne⟩)
  have ua : u ∉ A := fun h => Finset.disjoint_left.mp ay.1 h hu
  have va : v ∉ A := fun h => Finset.disjoint_left.mp ay.1 h hv
  have vd : v ≠ d := fun e => ry.1 (e ▸ hv)
  have ud := du.symm.ne
  have dw := arm.dw.ne
  have un := uv.ne
  have i : Reach G S {x} {v,u,w} :=
    first.tail (opening_step uv.symm du.symm (sy hv) (sy hu) first.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  have j : Reach G S {x,y} {v,u,w,y} :=
    second.tail (opening_step uv.symm du.symm (sy hv) (sy hu) second.wellFormed.2
      (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  by_cases high : alpha G A ≤ 2 * f G A {w,t}
  · have valid : WellFormed A {w,t} := Finset.insert_subset hw (Finset.singleton_subset_iff.mpr ht)
    have cover : Covers G A {w,t} {w,t} :=
      covers_opt ca valid valid (by simp) (by simp) (by omega)
    refine detached_group bad arm out part hy count cover
      (covers_pair cy (iy.1 v hv y hy vy)) ?_ ?_
    · exact i.tail (opening_step dt.symm du (sa ht) arm.hd i.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    · exact j.tail (opening_step dt.symm du (sa ht) arm.hd j.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
  · have pair := (pa t ht w hw tw).2.2.2
    rw [Finset.pair_comm t w] at pair
    have surplus : alpha G A + 1 ≤ 2 * f G A {t} := by omega
    have nested := (iy.2.2.1 u hu v hv y hy un uy vy).2.2.2.2.2.2
    have ea := earn_opt ca (H := {t}) (by simp [WellFormed, ht]) (.inl (by simp))
    have ei := earn_opt cy (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (.inl (by simp))
    have ej := earn_opt cy (Finset.insert_subset hu (Finset.insert_subset hv
      (Finset.singleton_subset_iff.mpr hy))) (.inl (by simp))
    refine detached_group_union bad arm out part hy count
      ⟨_, _, earn_apart ea ei ay, earn_apart ea ej ay, ?_⟩ ?_ ?_
    · rw [alpha_apart ay]
      omega
    · exact i.tail (opening_step dt.symm arm.dw (sa ht) arm.hd i.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))
    · exact j.tail (opening_step dt.symm arm.dw (sa ht) arm.hd j.wellFormed.2
        (by grind) (by grind) (by simp) (by ext; simp [jump]; grind))

end FoolsSolitaire
