module

public import LeanPractice.FoolsSolitaire.Openings.Batch
public import LeanPractice.FoolsSolitaire.Openings.SmallGroups

/-! # Three-branch schedules returning the shared vertex vacant -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A B C : Finset V} {p a b c v w z : V}

/-- In this order the middle branch needs only its contact. -/
theorem triple_batch_score (ca : Connected G A) (cb : Connected G B) (cc : Connected G C)
    (dab : Disjoint A B) (dbc : Disjoint B C) (dca : Disjoint C A)
    (ab : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (bc : ∀ x ∈ B, ∀ y ∈ C, ¬ G.Adj x y)
    (across : ∀ x ∈ C, ∀ y ∈ A, ¬ G.Adj x y)
    (pa : p ∉ A) (pb : p ∉ B) (pc : p ∉ C)
    (ha : G.Adj p a) (hb : G.Adj p b) (hc : G.Adj p c)
    (av : Edge G A a v) (bb : b ∈ B) (cz : Edge G C c z) :
    Batch G p (A ∪ B ∪ C) (2 * (f G A {a, v} + f G B {b} + f G C {z})) := by
  have aa := av.1
  have va := av.2.1
  have cm := cz.1
  have zc := cz.2.1
  have ba := Finset.disjoint_right.mp dab bb
  have bC := Finset.disjoint_left.mp dbc bb
  have aB := Finset.disjoint_left.mp dab aa
  have vB := Finset.disjoint_left.mp dab va
  have aC := Finset.disjoint_right.mp dca aa
  have vC := Finset.disjoint_right.mp dca va
  have zA := Finset.disjoint_left.mp dca zc
  have zB := Finset.disjoint_right.mp dbc zc
  have distinctA : A ∉ ({B, C} : Finset (Finset V)) := by grind
  have distinctB : B ∉ ({C} : Finset (Finset V)) := by grind
  let H : Finset V := insert a (insert z (insert b (insert v {p})))
  have play : Reach G (insert p (A ∪ B ∪ C)) {p} H := by
    refine threeBranchOpening (p := p) (uC := c) (by simp [WellFormed]) (by simp)
      ⟨by simp, by simp [aa], ha⟩ ⟨by simp [aa], by simp [va], av.2.2⟩
      ⟨by simp, by simp [bb], hb⟩ ⟨by simp, by simp [cm], hc⟩
      ⟨by simp [cm], by simp [zc], cz.2.2⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals grind
  have left : H ∩ A = {a, v} := by unfold H; ext; grind
  have middle : H ∩ B = {b} := by unfold H; ext; grind
  have right : H ∩ C = {z} := by unfold H; ext; grind
  have sep : Separated G {A, B, C} := by
    intro X hx Y hy hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨dab, ab⟩
    · exact ⟨dca.symm, fun x dx y dy e => across y dy x dx e.symm⟩
    · exact ⟨dab.symm, fun x dx y dy e => ab y dy x dx e.symm⟩
    · exact (hne rfl).elim
    · exact ⟨dbc, bc⟩
    · exact ⟨dca, across⟩
    · exact ⟨dbc.symm, fun x dx y dy e => bc y dy x dx e.symm⟩
    · exact (hne rfl).elim
  have union : carrier {A, B, C} = A ∪ B ∪ C := by ext; simp [carrier]
  rw [← union] at play
  have finish := batch_finish (p := p) sep (by rw [union]; simp [pa, pb, pc])
    play (by simp [H]) (by simp [ca, cb, cc]) (by simp [left, middle, right])
  rw [union, Finset.sum_insert distinctA, Finset.sum_insert distinctB,
    Finset.sum_singleton, left, middle, right, ← Nat.add_assoc] at finish
  exact finish

/-- The two complete schedules together cover the three independence numbers. -/
theorem triple_batch (ca : Connected G A) (cb : Connected G B) (cc : Connected G C)
    (dab : Disjoint A B) (dbc : Disjoint B C) (dca : Disjoint C A)
    (ab : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (bc : ∀ x ∈ B, ∀ y ∈ C, ¬ G.Adj x y)
    (across : ∀ x ∈ C, ∀ y ∈ A, ¬ G.Adj x y)
    (pa : p ∉ A) (pb : p ∉ B) (pc : p ∉ C)
    (ha : G.Adj p a) (hb : G.Adj p b) (hc : G.Adj p c)
    (av : Edge G A a v) (bw : Edge G B b w) (cz : Edge G C c z)
    (ba : PairBound G A) (bb : PairBound G B) (br : PairBound G C) :
    Batch G p (A ∪ B ∪ C) (alpha G A + alpha G B + alpha G C) := by
  by_cases enough : alpha G A + alpha G B + alpha G C ≤
      2 * (f G A {a, v} + f G B {b} + f G C {z})
  · exact batch_mono (triple_batch_score ca cb cc dab dbc dca ab bc across
      pa pb pc ha hb hc av bw.1 cz) enough
  · have rotated := triple_batch_score cb cc ca dbc dca dab bc across ab
      pb pc pa hb hc ha bw cz.1 av
    rw [Finset.union_comm (B ∪ C) A, ← Finset.union_assoc] at rotated
    have boundA := (letters_edge ca ba av).2.2
    have boundB := (letters_edge cb bb bw).2.1
    have boundC := (letters_edge cc br cz).1
    exact batch_mono rotated (by omega)

end FoolsSolitaire
