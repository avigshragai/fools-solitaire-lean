module

public import LeanPractice.FoolsSolitaire.Nested.Remove

/-! # Compulsory contacts in a counterexample to the nested bound -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S D : Finset V} {p q y a : V}

theorem badQ_compulsory (h : BadQ G S p q y) (hd : D ∈ largeParts G (S \ {p}))
    (hq : q ∉ D) (hy : y ∉ D) (ha : a ∈ D) (pa : G.Adj p a) :
    Compulsory G S a := by
  obtain ⟨part, size⟩ := mem_largeParts.mp hd
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp part
  apply (compulsory_iff (Finset.mem_sdiff.mp (sub ha)).1).mpr
  intro omitA
  obtain ⟨b, hb, ab⟩ := connected_neighbor conn size ha
  have bp := Finset.mem_sdiff.mp (sub hb)
  -- Removing a leaves the entire rooted remainder in the part containing p.
  have root := (rooted_split h.conn h.hs part).2.2.2
  have inside : insert p (off S p D) ⊆ S \ {a} := by
    apply Finset.insert_subset (by simp [h.hs, pa.ne])
    unfold off
    grind
  have hp : p ∈ insert p (off S p D) := Finset.mem_insert_self _ _
  obtain ⟨M, hm, pm⟩ := part_exists G (inside hp)
  have spread := connected_subset_closed root.2 inside (mem_parts_iff.mp hm).2 ⟨p, hp, pm⟩
  have qm : q ∈ M := spread (by simp [off, h.ht, h.hst.symm, hq])
  have ym : y ∈ M := spread (by simp [off, h.hy, h.hsy.symm, hy])
  exact nested_remove h omitA pa.ne.symm (by grind) (by grind) pa hm pm qm ym
    bp.1 (by simpa using bp.2) (by grind) (by grind) ab

theorem badQ_omitted (h : BadQ G S p q y) (hd : D ∈ largeParts G (S \ {p}))
    (hq : q ∉ D) (hy : y ∉ D) :
    ∀ I, MaximumIndependent G S I → p ∉ I := by
  obtain ⟨a, ha, v, hv, av⟩ := part_contact h.conn (Finset.singleton_subset_iff.mpr h.hs)
    (Finset.singleton_nonempty p) (mem_largeParts.mp hd).1
  have pa : G.Adj p a := Finset.mem_singleton.mp hv ▸ av.symm
  have forced := badQ_compulsory h hd hq hy ha pa
  intro I hi hp
  exact hi.1.2 p hp a (forced.2 I hi) pa

end FoolsSolitaire
