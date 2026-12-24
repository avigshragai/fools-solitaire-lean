module

public import LeanPractice.FoolsSolitaire.Local.Letters
public import LeanPractice.FoolsSolitaire.Core.PieceScores
public import LeanPractice.FoolsSolitaire.Graph.Cuts

/-! # Plays returning the shared vertex vacant -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {p : V} {A B D H : Finset V} {C : Finset (Finset V)} {m n : ℕ}

/-- Only the endpoint must return the hole at p. -/
def Batch (G : SimpleGraph V) (p : V) (D : Finset V) (n : ℕ) : Prop :=
  p ∉ D ∧ ∃ K, Reach G (insert p D) {p} K ∧ p ∈ K ∧
    Independent G D (pegs D K) ∧ n ≤ 2 * (pegs D K).card

theorem batch_mono (h : Batch G p D n) (le : m ≤ n) : Batch G p D m := by
  obtain ⟨out, K, play, hole, ind, count⟩ := h
  exact ⟨out, K, play, hole, ind, le.trans count⟩

theorem batch_combine (left : Batch G p A m) (right : Batch G p B n)
    (d : Disjoint A B) (cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    Batch G p (A ∪ B) (m + n) := by
  obtain ⟨pa, K, a, pk, ia, ca⟩ := left
  obtain ⟨pb, L, b, pl, ib, cb⟩ := right
  have subA : insert p A ⊆ insert p (A ∪ B) := by grind
  have subB : insert p B ⊆ insert p (A ∪ B) := by grind
  have valid : WellFormed (insert p (A ∪ B)) {p} := by simp [WellFormed]
  have start : ({p} : Finset V) ∩ insert p A = {p} := by grind
  rw [← start] at a
  have first := a.lift subA valid
  have empty : ({p} : Finset V) \ insert p A = ∅ := by grind
  rw [empty, Finset.empty_union] at first
  -- The only hole visible to the second play is the restored hole at p.
  have away : ∀ x ∈ B, x ∉ K := by
    intro x hx hk
    rcases Finset.mem_insert.mp (a.wellFormed.2 hk) with rfl | ha
    · exact pb hx
    · exact Finset.disjoint_left.mp d ha hx
  have restart : K ∩ insert p B = {p} := by grind
  rw [← restart] at b
  have both := first.trans (b.lift subB first.wellFormed.2)
  have split : pegs (A ∪ B) ((K \ insert p B) ∪ L) = pegs A K ∪ pegs B L := by
    ext x
    have dx : x ∈ A → x ∉ B := fun h => Finset.disjoint_left.mp d h
    have lx : x ∈ L → x = p ∨ x ∈ B := fun h => Finset.mem_insert.mp (b.wellFormed.2 h)
    have kx := away x
    simp only [pegs, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
    grind
  refine ⟨by simp [pa, pb], _, both, Finset.mem_union_right _ pl, ?_, ?_⟩
  · rw [split]
    exact ia.union ib cross
  · rw [split, Finset.card_union_of_disjoint (d.mono ia.1 ib.1), Nat.mul_add]
    exact Nat.add_le_add ca cb

theorem batch_finish (sep : Separated G C) (out : p ∉ carrier C)
    (play : Reach G (insert p (carrier C)) {p} H) (hole : p ∈ H)
    (conn : ∀ D ∈ C, Connected G D) (start : ∀ D ∈ C, (H ∩ D).Nonempty) :
    Batch G p (carrier C) (2 * ∑ D ∈ C, f G D (H ∩ D)) := by
  have restrict : ∀ D ∈ C, (H ∩ carrier C) ∩ D = H ∩ D := by
    intro D hd
    have sub : D ⊆ carrier C := fun x hx => Finset.mem_biUnion.mpr ⟨D, hd, hx⟩
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr sub]
  obtain ⟨K, rest, ind, score⟩ := piece_scores sep conn
    (show WellFormed (carrier C) (H ∩ carrier C) from Finset.inter_subset_right)
    (fun D hd => Or.inl (by rw [restrict D hd]; exact start D hd))
  have both := play.trans (rest.lift (Finset.subset_insert _ _) play.wellFormed.2)
  have same : pegs (carrier C) ((H \ carrier C) ∪ K) = pegs (carrier C) K := by
    ext x
    simp only [pegs, Finset.mem_sdiff, Finset.mem_union]
    tauto
  refine ⟨out, _, both, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hole, out⟩), ?_, ?_⟩
  · rwa [same]
  · rw [same, score, Finset.sum_congr rfl (fun D hd => congrArg (f G D) (restrict D hd))]

end FoolsSolitaire
