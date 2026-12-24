module

public import LeanPractice.FoolsSolitaire.Core.Play

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S H : Finset V}
  {p uA vA uB uC vC : V}

/-- Jump from A to p, then from B back to the contact of A.
The second branch needs only its contact. -/
theorem twoBranchOpening (valid : WellFormed S H) (hole : p ∈ H)
    (a : Edge G S p uA) (av : Edge G S uA vA) (b : Edge G S p uB)
    (ha : uA ∉ H) (hv : vA ∉ H) (hb : uB ∉ H)
    (ba : uB ≠ uA) (bv : uB ≠ vA) :
    Reach G S H (insert uB (insert vA H)) := by
  have first : Legal G S H vA uA p :=
    ⟨valid, av.2.1, a.2.1, a.1, av.2.2.ne.symm, ne_of_mem_of_not_mem hole hv |>.symm,
      a.2.2.ne.symm, av.2.2.symm, a.2.2.symm, hv, ha, hole⟩
  have second : Legal G S (jump H vA uA p) uB p uA := by
    refine ⟨first.wellFormed_jump, b.2.1, b.1, a.2.1, b.2.2.ne.symm, ba,
      a.2.2.ne, b.2.2.symm, a.2.2, ?_, ?_, ?_⟩
    · simp [jump, bv, ba, hb]
    · simp [jump, ne_of_mem_of_not_mem hole hv, a.2.2.ne]
    · simp [jump]
  have endpoint : jump (jump H vA uA p) uB p uA = insert uB (insert vA H) := by
    have absent : uA ∉ H.erase p := by simp [ha]
    rw [jump, jump, Finset.erase_insert_of_ne av.2.2.ne.symm,
      Finset.erase_insert absent, Finset.insert_comm p vA, Finset.insert_erase hole]
  rw [← endpoint]
  exact first.step.reach.tail second.step

/-- The first pair refills uA, so it can jump over p to uC in the second pair.
This specifies the exact holes without requiring a terminal position. -/
theorem threeBranchOpening (valid : WellFormed S H) (hole : p ∈ H)
    (a : Edge G S p uA) (av : Edge G S uA vA) (b : Edge G S p uB)
    (c : Edge G S p uC) (cv : Edge G S uC vC)
    (ha : uA ∉ H) (hv : vA ∉ H) (hb : uB ∉ H) (hc : uC ∉ H) (hw : vC ∉ H)
    (ba : uB ≠ uA) (bv : uB ≠ vA)
    (ca : uC ≠ uA) (cvA : uC ≠ vA) (cb : uC ≠ uB)
    (wa : vC ≠ uA) (wv : vC ≠ vA) (wb : vC ≠ uB) :
    Reach G S H (insert uA (insert vC (insert uB (insert vA H)))) := by
  have first := twoBranchOpening valid hole a av b ha hv hb ba bv
  exact first.trans (twoBranchOpening first.wellFormed.2 (by simp [hole]) c cv a
    (by simp [cb, cvA, hc]) (by simp [wb, wv, hw])
    (by simp [ba.symm, av.2.2.ne, ha]) ca.symm wa.symm)

end FoolsSolitaire
