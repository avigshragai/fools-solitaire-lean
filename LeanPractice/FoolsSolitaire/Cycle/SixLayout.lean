module

public import LeanPractice.FoolsSolitaire.Cycle.Arms

/-! # The board after opening both deferred arms of a six-cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A E : Finset V} {x y a b z t : V}

theorem deferred_alpha (h : Deferred G S x y a b A) (j : Deferred G S x y z t E) :
    alpha G S = alpha G (S \ {b,t}) := by
  obtain ⟨I, hi⟩ := alpha_attained G S
  have nb : b ∉ I := fun hb => hi.1.2 a (h.comp.2 I hi) b hb h.ab
  have nt : t ∉ I := fun ht => hi.1.2 z (j.comp.2 I hi) t ht j.ab
  have dis : Disjoint I ({b,t} : Finset V) := by simp [nb, nt]
  have bound := (hi.1.sdiff {b,t}).card_le_alpha
  rw [Finset.sdiff_eq_self_of_disjoint dis, hi.2] at bound
  exact le_antisymm bound (alpha_mono G Finset.sdiff_subset)

private theorem other_arm (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t}) : a ∈ E ∧ b ∈ E := by
  have at' : a ≠ t := fun e => Finset.disjoint_left.mp dis (by simp : a ∈ ({a,b} : Finset V))
    (by simp [e])
  have bt : b ≠ t := fun e => Finset.disjoint_left.mp dis (by simp : b ∈ ({a,b} : Finset V))
    (by simp [e])
  have closed := (mem_parts_iff.mp j.part).2.2
  have ha := closed x j.xA a (by simp [h.ha, at']) h.xa
  exact ⟨ha, closed a ha b (by simp [h.hb, bt]) h.ab⟩

private theorem other_side (j : Deferred G S x y z t E)
    (root : RootedAt G b (off S b A)) (bE : b ∈ E) (tA : t ∈ A) :
    insert b (off S b A) ⊆ E := by
  have closed := (mem_parts_iff.mp j.part).2
  refine connected_subset_closed root.2 (Finset.insert_subset (closed.1 bE) ?_)
    closed ⟨b, by simp, bE⟩
  intro u hu
  obtain ⟨hs, out⟩ := Finset.mem_sdiff.mp hu
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1,
    fun e => out ((Finset.mem_singleton.mp e).symm ▸ tA)⟩

private theorem middle_contact (bad : BadP G S x y)
    (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (C : Finset V) (hc : C ∈ parts G (A ∩ E)) : x ∈ C ∨ y ∈ C := by
  obtain ⟨conn, sub, close⟩ := mem_parts_iff.mp hc
  have ca := (mem_parts_iff.mp h.part).2
  have ce := (mem_parts_iff.mp j.part).2
  have part : C ∈ parts G (S \ {b,t}) := by
    refine mem_parts_iff.mpr ⟨conn, ?_, ?_⟩
    · intro u hu
      obtain ⟨ua, ue⟩ := Finset.mem_inter.mp (sub hu)
      have := ca.1 ua
      have := ce.1 ue
      grind
    · intro u hu v hv adj
      obtain ⟨ua, ue⟩ := Finset.mem_inter.mp (sub hu)
      exact close u hu v (Finset.mem_inter.mpr
        ⟨ca.2 u ua v (by grind) adj, ce.2 u ue v (by grind) adj⟩) adj
  obtain ⟨u, hu, v, hv, adj⟩ := part_contact bad.conn
    (Finset.insert_subset h.hb (Finset.singleton_subset_iff.mpr j.hb)) (by simp) part
  have step := close u hu x (Finset.mem_inter.mpr ⟨h.xA, j.xA⟩)
  obtain ⟨ua, ue⟩ := Finset.mem_inter.mp (sub hu)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · rcases h.contacts u ua adj.symm with rfl | rfl
    · exact .inl (step h.xa.symm)
    · exact .inr hu
  · rcases j.contacts u ue adj.symm with rfl | rfl
    · exact .inl (step j.xa.symm)
    · exact .inr hu

theorem deferred_layout (bad : BadP G S x y)
    (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t}) :
    let M := A ∩ E
    let D := off S b A
    let F := off S t E
    S \ {b,t} = M ∪ D ∪ F ∧ Apart G M D ∧ Apart G M F ∧ Apart G D F ∧
    x ∈ M ∧ a ∈ M ∧ z ∈ M ∧ y ∈ M ∧
    (largeParts G D).card = 1 ∧ (largeParts G F).card = 1 ∧
    RootedAt G b D ∧ RootedAt G t F ∧
    insert b D ⊆ E ∧ insert t F ⊆ A ∧
    ∀ C ∈ parts G M, x ∈ C ∨ y ∈ C := by
  obtain ⟨aE, bE⟩ := other_arm h j dis
  obtain ⟨zA, tA⟩ := other_arm j h dis.symm
  obtain ⟨_, sepA, _, rd⟩ := rooted_split bad.conn h.hb h.part
  obtain ⟨_, sepE, _, rf⟩ := rooted_split bad.conn j.hb j.part
  have de := other_side j rd bE tA
  have fa := other_side h rf tA bE
  refine ⟨?_, apart_subset_left sepA Finset.inter_subset_left,
    apart_subset_left sepE Finset.inter_subset_right,
    apart_subset_left sepE (fun _ hu => de (Finset.mem_insert_of_mem hu)),
    Finset.mem_inter.mpr ⟨h.xA, j.xA⟩, Finset.mem_inter.mpr ⟨h.aA, aE⟩,
    Finset.mem_inter.mpr ⟨zA, j.aA⟩, Finset.mem_inter.mpr ⟨h.yA, j.yA⟩,
    h.one, j.one, rd, rf, de, fa, middle_contact bad h j⟩
  have sa := (mem_parts_iff.mp h.part).2.1
  have se := (mem_parts_iff.mp j.part).2.1
  ext u
  unfold off
  grind

end FoolsSolitaire
