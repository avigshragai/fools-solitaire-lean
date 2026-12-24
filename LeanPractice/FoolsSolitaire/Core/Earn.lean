module

public import LeanPractice.FoolsSolitaire.Graph.Apart
public import LeanPractice.FoolsSolitaire.Core.PieceScores
public import LeanPractice.FoolsSolitaire.Openings.Batch

/-! # Doubled score bounds witnessed by independent endpoints -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S D A B H J K L : Finset V} {p : V} {m n : ℕ}

def Earn (G : SimpleGraph V) (D H : Finset V) (n : ℕ) : Prop :=
  ∃ K, Reach G D H K ∧ Independent G D (pegs D K) ∧ n ≤ 2 * (pegs D K).card

theorem earn_opt (conn : Connected G D) (valid : WellFormed D H)
    (start : H.Nonempty ∨ D.card = 1) : Earn G D H (2 * f G D H) := by
  obtain ⟨K, ⟨play, term⟩, count⟩ := f_attained G valid
  refine ⟨K, play, ?_, by rw [count]⟩
  rcases start with holes | one
  · exact term.independent conn (reach_holes_nonempty play holes)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp one
  refine ⟨Finset.sdiff_subset, ?_⟩
  intro u hu v hv adj
  exact adj.ne ((Finset.mem_singleton.mp (Finset.mem_sdiff.mp hu).1).trans
    (Finset.mem_singleton.mp (Finset.mem_sdiff.mp hv).1).symm)

theorem earn_fixed (valid : WellFormed D H) (ind : Independent G D (pegs D H)) :
    Earn G D H (2 * (pegs D H).card) :=
  ⟨H, .refl valid, ind, le_rfl⟩

private theorem join_endpoints (a : Reach G A J K) (b : Reach G B H L)
    (d : Disjoint A B) :
    ∃ T, Reach G (A ∪ B) (J ∪ H) T ∧ pegs (A ∪ B) T = pegs A K ∪ pegs B L := by
  have ja : J ⊆ A := a.wellFormed.1
  have hb : H ⊆ B := b.wellFormed.1
  have valid := Finset.union_subset_union ja hb
  have da := Finset.disjoint_left.mp d
  have left : (J ∪ H) ∩ A = J := by grind
  have right : (J ∪ H) ∩ B = H := by grind
  rw [← left] at a
  rw [← right] at b
  refine ⟨_, a.join b Finset.subset_union_left Finset.subset_union_right d valid, ?_⟩
  rw [pegs_join Finset.subset_union_left Finset.subset_union_right d
    a.wellFormed.2 b.wellFormed.2]
  simp [pegs]

theorem earn_apart (a : Earn G A J m) (b : Earn G B K n) (sep : Apart G A B) :
    Earn G (A ∪ B) (J ∪ K) (m + n) := by
  obtain ⟨_, left, ia, ca⟩ := a
  obtain ⟨_, right, ib, cb⟩ := b
  obtain ⟨T, play, eq⟩ := join_endpoints left right sep.1
  refine ⟨T, play, ?_, ?_⟩
  · rw [eq]
    exact ia.union ib sep.2
  · rw [eq, Finset.card_union_of_disjoint (sep.1.mono ia.1 ib.1), Nat.mul_add]
    exact Nat.add_le_add ca cb

theorem earn_batch (batch : Batch G p B n) (a : Earn G A J m)
    (sep : Apart G A B) (out : p ∉ A) :
    Earn G (insert p (A ∪ B)) (insert p J) (m + n) := by
  obtain ⟨_, L, first, hole, ib, cb⟩ := batch
  obtain ⟨_, second, ia, ca⟩ := a
  have d : Disjoint (insert p B) A := Finset.disjoint_insert_left.mpr ⟨out, sep.1.symm⟩
  obtain ⟨T, play, eq⟩ := join_endpoints first second d
  have board : insert p B ∪ A = insert p (A ∪ B) := by grind
  have start : ({p} : Finset V) ∪ J = insert p J := by grind
  have rest : pegs (insert p B) L = pegs B L := by unfold pegs; grind
  rw [board, start] at play
  rw [board, rest, Finset.union_comm (pegs B L)] at eq
  refine ⟨T, play, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
  · rw [eq]
    exact (ia.union ib sep.2).2
  · rw [eq, Finset.card_union_of_disjoint (sep.1.mono ia.1 ib.1), Nat.mul_add]
    exact Nat.add_le_add ca cb

theorem earn_after (play : Reach G S H K) (sub : A ⊆ S) (start : K ∩ A = J)
    (vacant : S \ A ⊆ K) (a : Earn G A J n) : n ≤ 2 * f G S H := by
  obtain ⟨L, localPlay, ind, count⟩ := a
  rw [← start] at localPlay
  have both := play.trans (localPlay.lift sub play.wellFormed.2)
  have eq : pegs S ((K \ A) ∪ L) = pegs A L := by unfold pegs; grind
  have full : Independent G S (pegs S ((K \ A) ∪ L)) := by
    rw [eq]
    exact ⟨ind.1.trans sub, ind.2⟩
  have finish : Finish G S H ((K \ A) ∪ L) := ⟨both, full.terminal both.wellFormed.2⟩
  rw [← eq] at count
  exact count.trans (Nat.mul_le_mul_left _ finish.le_f)

theorem earn_after_full (play : Reach G S H K) (a : Earn G S K n) :
    n ≤ 2 * f G S H :=
  earn_after play (Finset.Subset.refl _) (Finset.inter_eq_left.mpr play.wellFormed.2)
    (by simp) a

end FoolsSolitaire
