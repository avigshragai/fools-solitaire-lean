module

public import LeanPractice.FoolsSolitaire.Graph.Partition
public import LeanPractice.FoolsSolitaire.Graph.Independence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Independence numbers across separated boards -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B I J : Finset V} {C : Finset (Finset V)}

theorem Independent.union (hi : Independent G A I) (hj : Independent G B J)
    (cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    Independent G (A ∪ B) (I ∪ J) := by
  refine ⟨Finset.union_subset_union hi.1 hj.1, ?_⟩
  intro u hu v hv
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hi.2 u hu v hv
  · exact cross u (hi.1 hu) v (hj.1 hv)
  · exact fun e => cross v (hi.1 hv) u (hj.1 hu) e.symm
  · exact hj.2 u hu v hv

theorem alpha_add_disjoint (hd : Disjoint A B)
    (cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    alpha G (A ∪ B) = alpha G A + alpha G B := by
  apply le_antisymm
  · apply alpha_le
    intro I hi
    have sub := hi.1
    have cover : I = (I ∩ A) ∪ (I ∩ B) := by grind
    calc
      I.card = ((I ∩ A) ∪ (I ∩ B)).card := congrArg Finset.card cover
      _ ≤ (I ∩ A).card + (I ∩ B).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add (hi.restrict A).card_le_alpha (hi.restrict B).card_le_alpha
  · obtain ⟨I, hi, ci⟩ := alpha_attained G A
    obtain ⟨J, hj, cj⟩ := alpha_attained G B
    have h := (hi.union hj cross).card_le_alpha
    rw [Finset.card_union_of_disjoint (Disjoint.mono hi.1 hj.1 hd), ci, cj] at h
    exact h

theorem alpha_carrier (h : Separated G C) :
    alpha G (carrier C) = ∑ A ∈ C, alpha G A := by
  induction C using Finset.induction_on with
  | empty =>
    simp only [carrier, Finset.biUnion_empty, Finset.sum_empty]
    exact Nat.eq_zero_of_le_zero (alpha_le fun _ hi => by
      simpa using Finset.card_le_card hi.1)
  | @insert A C ha ih =>
    have tail : Separated G C := fun B hb D hd =>
      h B (Finset.mem_insert_of_mem hb) D (Finset.mem_insert_of_mem hd)
    have sep := fun B (hb : B ∈ C) =>
      h A (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem hb)
        (fun e => ha (e.symm ▸ hb))
    have disj : Disjoint A (carrier C) := by
      rw [carrier, Finset.disjoint_biUnion_right]
      exact fun B hb => (sep B hb).1
    have cross : ∀ u ∈ A, ∀ v ∈ carrier C, ¬ G.Adj u v := by
      intro u hu v hv
      obtain ⟨B, hb, hv⟩ := Finset.mem_biUnion.mp hv
      exact (sep B hb).2 u hu v hv
    have join : carrier (insert A C) = A ∪ carrier C := Finset.biUnion_insert
    rw [join, alpha_add_disjoint disj cross, ih tail, Finset.sum_insert ha]

theorem alpha_parts (G : SimpleGraph V) (S : Finset V) :
    alpha G S = ∑ A ∈ parts G S, alpha G A := by
  simpa only [carrier_parts] using alpha_carrier (parts_separated G S)

theorem maximum_on_part (hi : MaximumIndependent G S I) (ha : A ∈ parts G S) :
    MaximumIndependent G A (I ∩ A) := by
  have closed := (mem_parts_iff.mp ha).2
  have disj : Disjoint A (S \ A) := Finset.disjoint_left.mpr fun _ hu hv =>
    (Finset.mem_sdiff.mp hv).2 hu
  have cross : ∀ u ∈ A, ∀ v ∈ S \ A, ¬ G.Adj u v := by
    intro u hu v hv e
    obtain ⟨hs, out⟩ := Finset.mem_sdiff.mp hv
    exact out (closed.2 u hu v hs e)
  have add := alpha_add_disjoint disj cross
  rw [Finset.union_sdiff_of_subset closed.1] at add
  refine ⟨hi.1.restrict A, le_antisymm (hi.1.restrict A).card_le_alpha ?_⟩
  have bound := hi.deletion_bound A
  omega

end FoolsSolitaire
