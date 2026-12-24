module

public import LeanPractice.FoolsSolitaire.Graph.Components

/-! # Partition into connected parts and contact after deletion -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} {G : SimpleGraph V} {S A B Z : Finset V} {x : V}

theorem parts_separated (G : SimpleGraph V) (S : Finset V) :
    Separated G (parts G S) := by
  intro A hA B hB hne
  obtain ⟨ca, sa⟩ := mem_parts_iff.mp hA
  obtain ⟨cb, sb⟩ := mem_parts_iff.mp hB
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (Finset.Subset.antisymm (connected_subset_closed ca sa.1 sb ⟨x, hx, hy⟩)
      (connected_subset_closed cb sb.1 sa ⟨x, hy, hx⟩))
  exact ⟨hd, fun u hu v hv huv =>
    Finset.disjoint_left.mp hd (sa.2 u hu v (sb.1 hv) huv) hv⟩

theorem part_exists_unique (G : SimpleGraph V) (hx : x ∈ S) :
    ∃! A, A ∈ parts G S ∧ x ∈ A := by
  obtain ⟨A, hA, hxA⟩ := part_exists G hx
  refine ⟨A, ⟨hA, hxA⟩, ?_⟩
  rintro B ⟨hB, hxB⟩
  by_contra hne
  exact Finset.disjoint_left.mp (parts_separated G S B hB A hA hne).1 hxB hxA

variable [DecidableEq V]

theorem carrier_parts (G : SimpleGraph V) (S : Finset V) :
    carrier (parts G S) = S := by
  ext x
  rw [carrier, Finset.mem_biUnion]
  exact ⟨fun ⟨_, hA, hx⟩ => (mem_parts_iff.mp hA).2.1 hx, part_exists G⟩

theorem part_card_lt (hZS : Z ⊆ S) (hZ : Z.Nonempty) (hA : A ∈ parts G (S \ Z)) :
    A.card < S.card :=
  lt_of_le_of_lt (Finset.card_le_card (mem_parts_iff.mp hA).2.1)
    (Finset.card_lt_card (Finset.sdiff_ssubset hZS hZ))

theorem part_contact (hS : Connected G S) (hZS : Z ⊆ S) (hZ : Z.Nonempty)
    (hA : A ∈ parts G (S \ Z)) : ∃ u ∈ A, ∃ v ∈ Z, G.Adj u v := by
  obtain ⟨ca, sa⟩ := mem_parts_iff.mp hA
  have hAS : A ⊆ S := fun _ hu => (Finset.mem_sdiff.mp (sa.1 hu)).1
  have hne : A ≠ S := fun heq => (part_card_lt hZS hZ hA).ne (congrArg Finset.card heq)
  obtain ⟨u, hu, v, hv, hvA, huv⟩ := hS.2 A hAS ca.1 hne
  refine ⟨u, hu, v, ?_, huv⟩
  by_contra hvZ
  exact hvA (sa.2 u hu v (Finset.mem_sdiff.mpr ⟨hv, hvZ⟩) huv)

end FoolsSolitaire
