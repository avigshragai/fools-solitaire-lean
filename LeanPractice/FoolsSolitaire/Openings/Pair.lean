module

public import LeanPractice.FoolsSolitaire.Openings.Batch
public import LeanPractice.FoolsSolitaire.Openings.SmallGroups

/-! # Two-branch schedules that return the shared vertex vacant -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A B : Finset V} {p a b v w : V}

/-- The first branch needs an internal edge. The second needs only its contact. -/
theorem pair_batch_score (ca : Connected G A) (cb : Connected G B)
    (d : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (pa : p ∉ A) (pb : p ∉ B) (ha : G.Adj p a) (hb : G.Adj p b)
    (av : Edge G A a v) (bb : b ∈ B) :
    Batch G p (A ∪ B) (2 * (f G A {v} + f G B {b})) := by
  have aa := av.1
  have va := av.2.1
  have ba := Finset.disjoint_right.mp d bb
  have vb := Finset.disjoint_left.mp d va
  have ne : A ≠ B := fun eq => ba (eq.symm ▸ bb)
  have play : Reach G (insert p (A ∪ B)) {p} (insert b (insert v {p})) := by
    refine twoBranchOpening (uA := a) (p := p) (by simp [WellFormed]) (by simp)
      ⟨by simp, by simp [aa], ha⟩ ⟨by simp [aa], by simp [va], av.2.2⟩
      ⟨by simp, by simp [bb], hb⟩ ?_ ?_ ?_ ?_ ?_
    all_goals grind
  have sep : Separated G {A, B} := by
    intro X hx Y hy hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨d, cross⟩
    · exact ⟨d.symm, fun y yy x xx e => cross x xx y yy e.symm⟩
    · exact (hne rfl).elim
  have union : carrier {A, B} = A ∪ B := by ext; simp [carrier]
  have left : insert b (insert v {p}) ∩ A = {v} := by ext; grind
  have right : insert b (insert v {p}) ∩ B = {b} := by ext; grind
  rw [← union] at play
  have finish := batch_finish (p := p) sep (by rw [union]; simp [pa, pb]) play (by simp)
    (by simp [ca, cb]) (by simp [left, right])
  rw [union, Finset.sum_insert (by simpa using ne), Finset.sum_singleton, left, right] at finish
  exact finish

/-- Exchange the branches to obtain the other schedule, then choose one whole play. -/
private theorem choose_pair (ca : Connected G A) (cb : Connected G B)
    (d : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (pa : p ∉ A) (pb : p ∉ B) (ha : G.Adj p a) (hb : G.Adj p b)
    (av : Edge G A a v) (bw : Edge G B b w)
    {n : ℕ} (bound : n ≤ (f G A {a} + f G A {v}) + (f G B {b} + f G B {w})) :
    Batch G p (A ∪ B) n := by
  by_cases enough : n ≤ 2 * (f G A {v} + f G B {b})
  · exact batch_mono (pair_batch_score ca cb d cross pa pb ha hb av bw.1) enough
  · rw [Finset.union_comm]
    have rev := pair_batch_score cb ca d.symm
      (fun y yy x xx e => cross x xx y yy e.symm) pb pa hb ha bw av.1
    exact batch_mono rev (by omega)

theorem pair_batch (ca : Connected G A) (cb : Connected G B)
    (d : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (pa : p ∉ A) (pb : p ∉ B) (ha : G.Adj p a) (hb : G.Adj p b)
    (av : Edge G A a v) (bw : Edge G B b w)
    (ba : PairBound G A) (bb : PairBound G B) :
    Batch G p (A ∪ B) (alpha G A + alpha G B) :=
  choose_pair ca cb d cross pa pb ha hb av bw
    (Nat.add_le_add (letters_edge ca ba av).1 (letters_edge cb bb bw).1)

theorem pair_batch_bonus (ca : Connected G A) (cb : Connected G B)
    (d : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (pa : p ∉ A) (pb : p ∉ B) (ha : G.Adj p a) (hb : G.Adj p b)
    (av : Edge G A a v) (bw : Edge G B b w)
    (bonusA : alpha G A + 1 ≤ f G A {a} + f G A {v})
    (bonusB : alpha G B + 1 ≤ f G B {b} + f G B {w}) :
    Batch G p (A ∪ B) (alpha G A + alpha G B + 2) :=
  choose_pair ca cb d cross pa pb ha hb av bw (by omega)

end FoolsSolitaire
