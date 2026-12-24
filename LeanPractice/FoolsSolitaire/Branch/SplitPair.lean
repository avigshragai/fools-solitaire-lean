module

public import LeanPractice.FoolsSolitaire.Branch.Tools

/-! # Returns using two large components at a branch vertex -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B A D R : Finset V} {x c p u v : V}

-- The first jump leaves p and c vacant. The next two are vuc and xcu.
private theorem split_play (hx : x ∉ B) (hc : c ∈ B) (xc : G.Adj x c)
    (split : B \ {c} = (A ∪ D) ∪ R) (sep : Apart G A D)
    (rest : Apart G (A ∪ D) R) (batch : Batch G c R (alpha G R))
    (ca : Connected G A) (cd : Connected G D)
    (hp : p ∈ A) (cp : G.Adj c p) (cu : G.Adj c u) (uv : Edge G D u v) :
    ∃ k, Return G B x c k ∧
      2 * f G A {p} + 2 * f G D {v} + alpha G R ≤ 2 * k := by
  have hu := uv.1
  have hv := uv.2.1
  have dis := Finset.disjoint_left.mp sep.1 hp
  have sub : A ∪ D ⊆ B \ {c} := by rw [split]; exact Finset.subset_union_left
  have ⟨pb, _⟩ := Finset.mem_sdiff.mp (sub (Finset.mem_union_left _ hp))
  have ⟨ub, uc⟩ := Finset.mem_sdiff.mp (sub (Finset.mem_union_right _ hu))
  have ⟨vb, vc⟩ := Finset.mem_sdiff.mp (sub (Finset.mem_union_right _ hv))
  have first : Step G (insert x B) {x} {p, c} :=
    opening_step cp.symm xc.symm (by simp [pb]) (by simp [hc]) (by simp)
      (by grind) (by grind) (by simp) (by ext; simp [jump])
  have play : Reach G (insert x B) {p, c} (insert x (insert v {p, c})) := by
    refine twoBranchOpening (p := c) (uA := u) first.wellFormed.2 (by simp)
      ⟨by simp [hc], by simp [ub], cu⟩ ⟨by simp [ub], by simp [vb], uv.2.2⟩
      ⟨by simp [hc], by simp, xc.symm⟩ ?_ ?_ ?_ ?_ ?_
    all_goals grind
  have left := earn_opt ca (Finset.singleton_subset_iff.mpr hp) (.inl (by simp))
  have right := earn_opt cd (Finset.singleton_subset_iff.mpr hv) (.inl (by simp))
  apply return_group hx hc split rest batch (earn_apart left right sep)
  rw [show ({x, c} ∪ ({p} ∪ {v}) : Finset V) = insert x (insert v {p, c}) by ext; grind]
  exact first.reach.trans play

theorem split_pair_return (B : Finset V) (conn : Connected G B) (ih : Below G B)
    (hc : c ∈ B) (hx : x ∉ B) (xc : G.Adj x c)
    (count : (largeParts G (B \ {c})).card = 2 ∨ 4 ≤ (largeParts G (B \ {c})).card) :
    ∃ k, Return G B x c k ∧ alpha G (B \ {c}) ≤ 2 * k := by
  have root : RootedAt G c (B \ {c}) := by
    refine ⟨by simp, ?_⟩
    rwa [show insert c (B \ {c}) = B by ext; grind]
  obtain ⟨A, ha⟩ := Finset.card_pos.mp
    (show 0 < (largeParts G (B \ {c})).card by omega)
  obtain ⟨ea, sa, ra, ka⟩ := large_peel root ha
  have cardA := congrArg Finset.card ka
  rw [Finset.card_erase_of_mem ha] at cardA
  obtain ⟨D, hd⟩ := Finset.card_pos.mp
    (show 0 < (largeParts G ((B \ {c}) \ A)).card by omega)
  obtain ⟨ed, sd, rd, kd⟩ := large_peel ra hd
  have batch := rooted_batch ih hc
    (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)) rd
    (by rw [kd, Finset.card_erase_of_mem hd]; omega)
  rw [ed, apart_union_right] at sa
  have rest := apart_union_left.mpr ⟨sa.2, sd⟩
  have split := ea.trans ((congrArg (fun T => A ∪ T) ed).trans
    (Finset.union_assoc _ _ _).symm)
  obtain ⟨pa, na⟩ := mem_largeParts.mp ha
  obtain ⟨pd, nd⟩ := mem_largeParts.mp hd
  obtain ⟨p, q, cp, pq⟩ := rooted_pair root pa na
  obtain ⟨u, v, cu, uv⟩ := rooted_pair ra pd nd
  obtain ⟨ca, subA⟩ := mem_parts_iff.mp pa
  obtain ⟨cd, subD⟩ := mem_parts_iff.mp pd
  have ia := below_piece ih ca (subA.1.trans Finset.sdiff_subset) hc
    (fun h => root.1 (subA.1 h)) na
  have id' := below_piece ih cd (subD.1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
    hc (fun h => ra.1 (subD.1 h)) nd
  have boundA := (letters_edge ca ia.1 pq).1
  have boundD := (letters_edge cd id'.1 uv).1
  obtain ⟨i, ri, li⟩ := split_play hx hc xc split sa.1 rest batch ca cd pq.1 cp cu uv
  rw [split, alpha_apart rest, alpha_apart sa.1]
  rw [Finset.union_comm A D] at split rest
  obtain ⟨j, rj, lj⟩ := split_play hx hc xc split (apart_symm sa.1) rest batch cd ca uv.1 cu cp pq
  rcases le_total i j with h | h
  · exact ⟨j, rj, by omega⟩
  · exact ⟨i, ri, by omega⟩

end FoolsSolitaire
