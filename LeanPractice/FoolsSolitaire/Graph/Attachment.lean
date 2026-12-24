module

public import LeanPractice.FoolsSolitaire.Graph.Cuts

/-! # Contacts of connected parts after deleting vertices -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S H : Finset V}
  {c t a z i r : V}

private theorem singleton_contact (hS : Connected G S) (hc : c ∈ S)
    {A : Finset V} (hA : A ∈ parts G (S \ {c})) : ∃ u ∈ A, G.Adj c u := by
  obtain ⟨u, hu, v, hv, huv⟩ :=
    part_contact hS (Finset.singleton_subset_iff.mpr hc) (Finset.singleton_nonempty c) hA
  exact ⟨u, hu, Finset.mem_singleton.mp hv ▸ huv.symm⟩

theorem leaf_delete_connected (hS : Connected G S) (leaf : LeafAt G S c t) :
    Connected G (S \ {c}) := by
  obtain ⟨⟨hc, ht, hct⟩, unique⟩ := leaf
  have ht' : t ∈ S \ {c} := Finset.mem_sdiff.mpr
    ⟨ht, fun h => hct.ne (Finset.mem_singleton.mp h).symm⟩
  obtain ⟨A, hA, htA⟩ := part_exists G ht'
  obtain ⟨ca, closed⟩ := mem_parts_iff.mp hA
  have heq : A = S \ {c} := by
    refine Finset.Subset.antisymm closed.1 ?_
    intro x hx
    obtain ⟨B, hB, hxB⟩ := part_exists G hx
    obtain ⟨u, hu, hcu⟩ := singleton_contact hS hc hB
    obtain ⟨cb, sub, _⟩ := mem_parts_iff.mp hB
    have htB : t ∈ B := unique u (Finset.mem_sdiff.mp (sub hu)).1 hcu ▸ hu
    exact connected_subset_closed cb sub closed ⟨t, htB, htA⟩ hxB
  exact heq ▸ ca

theorem common_part_of_nonadjacent (hS : Connected G S) (ha : a ∈ S) (hz : z ∈ S)
    (haz : a ≠ z) (hn : ¬ G.Adj a z) :
    ∃ A ∈ parts G (S \ {a,z}), (∃ b ∈ A, G.Adj a b) ∧ (∃ d ∈ A, G.Adj z d) := by
  have hz' : z ∈ S \ {a} := Finset.mem_sdiff.mpr
    ⟨hz, fun h => haz (Finset.mem_singleton.mp h).symm⟩
  obtain ⟨B, hB, hzB⟩ := part_exists G hz'
  obtain ⟨b, hb, hab⟩ := singleton_contact hS ha hB
  have hb' : b ∈ B \ {z} := Finset.mem_sdiff.mpr
    ⟨hb, fun h => hn (Finset.mem_singleton.mp h ▸ hab)⟩
  obtain ⟨A, hA, hbA⟩ := part_exists G hb'
  obtain ⟨cb, closedB⟩ := mem_parts_iff.mp hB
  obtain ⟨ca, closedA⟩ := mem_parts_iff.mp hA
  refine ⟨A, mem_parts_iff.mpr ⟨ca, ?_⟩, ⟨b, hbA, hab⟩, singleton_contact cb hzB hA⟩
  -- An edge out of A must stay in B before the second deletion.
  constructor
  · intro u hu
    obtain ⟨huB, huz⟩ := Finset.mem_sdiff.mp (closedA.1 hu)
    obtain ⟨huS, hua⟩ := Finset.mem_sdiff.mp (closedB.1 huB)
    exact Finset.mem_sdiff.mpr ⟨huS, fun h => (Finset.mem_insert.mp h).elim
      (fun e => hua (Finset.mem_singleton.mpr e)) huz⟩
  · intro u hu v hv huv
    obtain ⟨hvS, out⟩ := Finset.mem_sdiff.mp hv
    have hv' : v ∈ S \ {a} := Finset.mem_sdiff.mpr
      ⟨hvS, fun h => out (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp h)))⟩
    have hvB := closedB.2 u (Finset.mem_sdiff.mp (closedA.1 hu)).1 v hv' huv
    exact closedA.2 u hu v (Finset.mem_sdiff.mpr
      ⟨hvB, fun h => out (Finset.mem_insert.mpr (.inr h))⟩) huv

omit [DecidableEq V] in
theorem contact_exchange (hH : Connected G H) (size : 3 ≤ H.card)
    (hi : i ∈ H) (hr : r ∈ H) (hir : i ≠ r) :
    (∃ q ∈ H, q ≠ i ∧ G.Adj r q) ∨ (∃ q ∈ H, q ≠ r ∧ G.Adj i q) := by
  classical
  have sub : ({i,r} : Finset V) ⊆ H := by
    intro u hu
    rcases Finset.mem_insert.mp hu with e | h
    · exact e.symm ▸ hi
    · exact Finset.singleton_subset_iff.mpr hr h
  have proper : ({i,r} : Finset V) ≠ H := by
    intro heq
    simp [← heq, hir] at size
  obtain ⟨u, hu, q, hq, out, adj⟩ := hH.2 {i,r} sub (Finset.insert_nonempty _ _) proper
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu out
  rcases hu with rfl | rfl
  · exact .inr ⟨q, hq, fun e => out (.inr e), adj⟩
  · exact .inl ⟨q, hq, fun e => out (.inl e), adj⟩

end FoolsSolitaire
