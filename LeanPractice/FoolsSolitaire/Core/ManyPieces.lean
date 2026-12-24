module

public import LeanPractice.FoolsSolitaire.Graph.Partition
public import LeanPractice.FoolsSolitaire.Core.Join

/-! # Replaying a finite family of disjoint plays -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S H D : Finset V} {C : Finset (Finset V)} {K : Finset V → Finset V}

private theorem in_carrier (hD : D ∈ C) : D ⊆ carrier C :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨D, hD, hx⟩

private theorem endpoints_subset (plays : ∀ A ∈ C, Reach G A (H ∩ A) (K A)) :
    C.biUnion K ⊆ carrier C := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
  exact in_carrier hA ((plays A hA).wellFormed.2 hxA)

/-- The combined holes restrict to the prescribed endpoint on every piece. -/
theorem many_restrict (disj : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B)
    (plays : ∀ A ∈ C, Reach G A (H ∩ A) (K A)) (hD : D ∈ C) :
    ((H \ carrier C) ∪ C.biUnion K) ∩ D = K D := by
  ext x
  rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨(ho | ⟨A, hA, hx⟩), hd⟩
    · exact (ho.2 (in_carrier hD hd)).elim
    · have eq : A = D := by
        by_contra ne
        exact Finset.disjoint_left.mp (disj A hA D hD ne) ((plays A hA).wellFormed.2 hx) hd
      exact eq ▸ hx
  · exact fun hx => ⟨Or.inr ⟨D, hD, hx⟩, (plays D hD).wellFormed.2 hx⟩

/-- Replay the remaining pieces first, then lift the last play. -/
theorem reach_many (disj : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B)
    (sub : carrier C ⊆ S) (valid : WellFormed S H)
    (plays : ∀ A ∈ C, Reach G A (H ∩ A) (K A)) :
    Reach G S H ((H \ carrier C) ∪ C.biUnion K) := by
  induction C using Finset.induction_on with
  | empty => simpa [carrier] using (Reach.refl (G := G) valid)
  | @insert D C fresh ih =>
    have hd := Finset.mem_insert_self D C
    have rest : C ⊆ insert D C := Finset.subset_insert _ _
    have tailPlays := fun A (hA : A ∈ C) => plays A (rest hA)
    have ds := (in_carrier hd).trans sub
    rw [show carrier (insert D C) = D ∪ carrier C by
      simp only [carrier, Finset.biUnion_insert, id_eq]] at sub ⊢
    have first := ih (fun A ha B hb => disj A (rest ha) B (rest hb))
      (fun _ hx => sub (Finset.mem_union_right _ hx)) tailPlays
    have away : ∀ x ∈ D, x ∉ carrier C := by
      intro x hx hc
      obtain ⟨A, ha, hxa⟩ := Finset.mem_biUnion.mp hc
      exact Finset.disjoint_left.mp (disj D hd A (rest ha)
        (fun e => fresh (e.symm ▸ ha))) hx hxa
    have same : ((H \ carrier C) ∪ C.biUnion K) ∩ D = H ∩ D := by
      ext x
      by_cases hx : x ∈ D
      · have out : x ∉ C.biUnion K := fun h => away x hx (endpoints_subset tailPlays h)
        simp [hx, away x hx, out]
      · simp [hx]
    have last := plays D hd
    rw [← same] at last
    have both := first.trans (last.lift ds first.wellFormed.2)
    rw [Finset.biUnion_insert]
    convert both using 1
    ext x
    have out : x ∈ D → x ∉ C.biUnion K :=
      fun hx h => away x hx (endpoints_subset tailPlays h)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

/-- Count the untouched exterior once and each local endpoint once. -/
theorem card_pegs_many (disj : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B)
    (sub : carrier C ⊆ S) (plays : ∀ A ∈ C, Reach G A (H ∩ A) (K A)) :
    (pegs S ((H \ carrier C) ∪ C.biUnion K)).card =
      (pegs (S \ carrier C) H).card + ∑ D ∈ C, (pegs D (K D)).card := by
  let P := fun D => pegs D (K D)
  have inside : C.biUnion P ⊆ carrier C := by
    intro x hx
    obtain ⟨A, ha, hp⟩ := Finset.mem_biUnion.mp hx
    exact in_carrier ha (Finset.mem_sdiff.mp hp).1
  have split : pegs S ((H \ carrier C) ∪ C.biUnion K) =
      pegs (S \ carrier C) H ∪ C.biUnion P := by
    ext x
    by_cases hc : x ∈ carrier C
    · have localPeg : ∀ A ∈ C, x ∈ A → (x ∈ P A ↔ x ∉ (H \ carrier C) ∪ C.biUnion K) := by
        intro A ha hx
        unfold P pegs
        rw [← many_restrict disj plays ha, Finset.mem_sdiff, Finset.mem_inter]
        simp [hx]
      rw [Finset.mem_union, Finset.mem_biUnion]
      simp only [pegs, Finset.mem_sdiff, sub hc, hc, not_true_eq_false, and_false,
        false_and, false_or, true_and]
      obtain ⟨A, ha, hx⟩ := Finset.mem_biUnion.mp hc
      exact ⟨fun h => ⟨A, ha, (localPeg A ha hx).mpr h⟩, fun ⟨B, hb, hp⟩ =>
        (localPeg B hb (Finset.mem_sdiff.mp hp).1).mp hp⟩
    · have noPeg : x ∉ C.biUnion P := fun h => hc (inside h)
      have noHole : x ∉ C.biUnion K := fun h => hc (endpoints_subset plays h)
      simp [pegs, hc, noPeg, noHole]
  have outside : Disjoint (pegs (S \ carrier C) H) (C.biUnion P) :=
    Finset.disjoint_left.mpr fun _ hx hp =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (inside hp)
  have pair : (C : Set (Finset V)).PairwiseDisjoint P :=
    fun A ha B hb ne => (disj A ha B hb ne).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [split, Finset.card_union_of_disjoint outside, Finset.card_biUnion pair]

end FoolsSolitaire
