module

public import LeanPractice.FoolsSolitaire.Core.Join
public import LeanPractice.FoolsSolitaire.Branch.Return

/-! # Finish a branch and continue on the remaining board -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B M H J K : Finset V} {x y c : V} {k : ℕ}

-- A terminal adjacent pair belongs to a full component. No vertex of that
-- component could have been vacant earlier, even on a disconnected board.
private theorem safe_contact (fin : Finish G M J K)
    (opened : ∀ A : Finset V, A ⊆ M → x ∈ A →
      (∀ u ∈ A, ∀ v ∈ M, G.Adj u v → v ∈ A) → ∃ u ∈ J, u ∈ A)
    {p : V} (hp : p ∈ pegs M K) (hx : x ∈ pegs M K) (adj : G.Adj p x) : False := by
  classical
  let A := fun q => q ∈ pegs M K ∧ ∃ u ∈ pegs M K, G.Adj u q
  have closed : ∀ q r, A q → r ∈ M → G.Adj q r → A r := by
    rintro q r ⟨hq, u, hu, uq⟩ hr qr
    refine ⟨Finset.mem_sdiff.mpr ⟨hr, ?_⟩, q, hq, qr⟩
    intro vac
    obtain ⟨um, nu⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨qm, nq⟩ := Finset.mem_sdiff.mp hq
    exact fin.2.2 u q r ⟨fin.2.1, um, qm, hr, uq.ne, fun e => nu (e.symm ▸ vac),
      qr.ne, uq, qr, nu, nq, vac⟩
  have seed : ∃ q ∈ J, A q := by
    obtain ⟨q, hq, aq⟩ := opened (M.filter A) (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx, p, hp, adj⟩)
      (fun u hu v hv e => Finset.mem_filter.mpr ⟨hv, closed u v (Finset.mem_filter.mp hu).2 hv e⟩)
    exact ⟨q, hq, (Finset.mem_filter.mp aq).2⟩
  have persists : ∀ L, Reach G M J L → ∃ q ∈ L, A q := by
    intro L play
    induction play with
    | refl => exact seed
    | tail _ step ih =>
      obtain ⟨u, v, r, legal, rfl⟩ := step
      obtain ⟨q, hq, aq⟩ := ih
      by_cases eq : q = r
      · subst q
        obtain ⟨_, _, vm, _, _, _, _, _, vr, _⟩ := legal
        exact ⟨v, by simp [jump], closed r v aq vm vr.symm⟩
      · exact ⟨q, by simp [jump, eq, hq], aq⟩
  obtain ⟨q, hq, aq⟩ := persists K fin.1
  exact (Finset.mem_sdiff.mp aq.1).2 hq


private theorem continue_score (d : Disjoint B M) (hx : x ∈ M)
    (cut : ∀ u ∈ B, ∀ v ∈ M, G.Adj u v → u = c ∧ v = x)
    (play : Reach G (insert x B) {x} H) (vc : c ∈ H)
    (ind : Independent G B (pegs B H)) (count : k ≤ (pegs B H).card)
    {I : Finset V} (sub : I ⊆ M) (start : I ∩ insert x B = {x})
    (next : ((I \ insert x B) ∪ H) ∩ M = J)
    (opened : ∀ A : Finset V, A ⊆ M → x ∈ A →
      (∀ u ∈ A, ∀ v ∈ M, G.Adj u v → v ∈ A) → ∃ u ∈ J, u ∈ A) :
    k + f G M J ≤ f G (B ∪ M) I := by
  have a : insert x B ⊆ B ∪ M :=
    Finset.insert_subset (Finset.mem_union_right _ hx) Finset.subset_union_left
  have b : M ⊆ B ∪ M := Finset.subset_union_right
  rw [← start] at play
  have first := play.lift a (show WellFormed (B ∪ M) I from sub.trans b)
  obtain ⟨L, fin, score⟩ := f_attained G
    (show WellFormed M J by rw [← next]; exact Finset.inter_subset_right)
  have rest := fin.1
  rw [← next] at rest
  have both := first.trans (rest.lift b first.wellFormed.2)
  have split : pegs (B ∪ M) ((((I \ insert x B) ∪ H) \ M) ∪ L) =
      pegs B H ∪ pegs M L := by
    ext u
    have out : u ∈ B → u ∉ M := fun h => Finset.disjoint_left.mp d h
    have inside : u ∈ L → u ∈ M := fun h => fin.2.1 h
    simp only [pegs, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
    grind
  have cross : ∀ u ∈ pegs B H, ∀ v ∈ pegs M L, ¬ G.Adj u v := by
    intro u hu v hv e
    obtain ⟨ub, nu⟩ := Finset.mem_sdiff.mp hu
    exact nu ((cut u ub v (Finset.mem_sdiff.mp hv).1 e).1.symm ▸ vc)
  have term : Terminal G (B ∪ M) ((((I \ insert x B) ∪ H) \ M) ∪ L) := by
    refine ⟨both.wellFormed.2, ?_⟩
    rintro p q r ⟨_, ps, qs, rs, pq, pr, qr, ep, eq, np, nq, hr⟩
    have pp := Finset.mem_sdiff.mpr ⟨ps, np⟩
    have qp := Finset.mem_sdiff.mpr ⟨qs, nq⟩
    unfold pegs at split
    rw [split] at pp qp
    rcases Finset.mem_union.mp pp with pb | pm <;>
      rcases Finset.mem_union.mp qp with qb | qm
    · exact ind.2 p pb q qb ep
    · exact cross p pb q qm ep
    · exact cross q qb p pm ep.symm
    · obtain ⟨qM, qL⟩ := Finset.mem_sdiff.mp qm
      rcases Finset.mem_union.mp rs with rb | rm
      · have qx := (cut r rb q qM eq.symm).2
        subst q
        exact safe_contact fin opened pm qm ep
      · obtain ⟨pM, pL⟩ := Finset.mem_sdiff.mp pm
        exact fin.2.2 p q r ⟨fin.2.1, pM, qM, rm, pq, pr, qr, ep, eq, pL, qL,
          (Finset.mem_union.mp hr).resolve_left fun h => (Finset.mem_sdiff.mp h).2 rm⟩
  have bound := Finish.le_f ⟨both, term⟩
  rw [split, Finset.card_union_of_disjoint (d.mono ind.1
    (show pegs M L ⊆ M from Finset.sdiff_subset)), score] at bound
  exact (Nat.add_le_add_right count _).trans bound

private theorem restriction (d : Disjoint B M) (sub : H ⊆ insert x B) :
    ∀ u ∈ M, u ∈ H → u = x := by
  intro u um uh
  exact (Finset.mem_insert.mp (sub uh)).resolve_right fun ub => Finset.disjoint_left.mp d ub um

/-- A return allows either ordinary continuation, including one that refills x. -/
theorem Return.join (ret : Return G B x c k) (d : Disjoint B M)
    (hx : x ∈ M) (hy : y ∈ M) (xy : x ≠ y)
    (cut : ∀ u ∈ B, ∀ v ∈ M, G.Adj u v → u = c ∧ v = x) :
    k + f G M {x} ≤ f G (B ∪ M) {x} ∧
    k + f G M {x,y} ≤ f G (B ∪ M) {x,y} := by
  obtain ⟨_, _, H, play, vx, vc, ind, count⟩ := ret
  have ny : y ∉ B := fun h => Finset.disjoint_left.mp d h hy
  have h := restriction d play.wellFormed.2
  constructor
  · refine continue_score d hx cut play vc ind count (by simp [hx])
      (by ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; grind) ?_ ?_
    · ext u
      specialize h u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      grind
    · exact fun _ _ ax _ => ⟨x, by simp, ax⟩
  · refine continue_score d hx cut play vc ind count
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; grind) ?_ ?_
    · ext u
      specialize h u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      grind
    · exact fun _ _ ax _ => ⟨x, by simp, ax⟩

/-- With x filled, connectivity ensures the hole at y opens its component. -/
theorem Reach.join_occupied (play : Reach G (insert x B) {x} H)
    (ox : x ∉ H) (vc : c ∈ H) (ind : Independent G B (pegs B H))
    (count : k ≤ (pegs B H).card) (d : Disjoint B M) (hx : x ∈ M)
    (hy : y ∈ M) (xy : x ≠ y) (link : ∀ A : Finset V, A ⊆ M → x ∈ A →
      (∀ u ∈ A, ∀ v ∈ M, G.Adj u v → v ∈ A) → y ∈ A)
    (cut : ∀ u ∈ B, ∀ v ∈ M, G.Adj u v → u = c ∧ v = x) :
    k + f G M {y} ≤ f G (B ∪ M) {x,y} := by
  have ny : y ∉ B := fun h => Finset.disjoint_left.mp d h hy
  refine continue_score d hx cut play vc ind count
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; grind) ?_ ?_
  · ext u
    have h := restriction d play.wellFormed.2 u
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    grind
  · exact fun A sub ax closed => ⟨y, by simp, link A sub ax closed⟩

end FoolsSolitaire
