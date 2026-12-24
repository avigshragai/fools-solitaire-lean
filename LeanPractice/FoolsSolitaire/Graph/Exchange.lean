module

public import LeanPractice.FoolsSolitaire.Graph.Maxima

/-! # Independent sets at leaves and compulsory vertices -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S A : Finset V} {c t : V}

theorem alpha_leaf_exchange (leaf : LeafAt G S c t) :
    alpha G S = 1 + alpha G (S \ {c, t}) := by
  apply le_antisymm
  · rw [Nat.add_comm]
    exact alpha_le_delete_pair_add_one leaf.1.omissible_or
  obtain ⟨I, hi, hc⟩ := alpha_attained G (S \ {c, t})
  have away : ∀ v ∈ I, ¬ G.Adj c v := by
    intro v hv e
    obtain ⟨hs, hout⟩ := Finset.mem_sdiff.mp (hi.1 hv)
    exact hout (by simp [leaf.2 v hs e])
  have out : c ∉ I := fun h => (Finset.mem_sdiff.mp (hi.1 h)).2 (by simp)
  have enlarged : Independent G S (insert c I) := by
    refine ⟨Finset.insert_subset leaf.1.1 (hi.1.trans Finset.sdiff_subset), ?_⟩
    intro u hu' v hv'
    rcases Finset.mem_insert.mp hu' with rfl | hu <;>
      rcases Finset.mem_insert.mp hv' with rfl | hv
    · simp
    · exact away _ hv
    · exact fun e => away _ hu e.symm
    · exact hi.2 _ hu _ hv
  simpa only [Finset.card_insert_of_notMem out, hc, Nat.add_comm] using enlarged.card_le_alpha

theorem alpha_delete_compulsory (ht : Compulsory G S t) :
    alpha G S = 1 + alpha G (S \ {t}) := by
  obtain ⟨I, hi⟩ := alpha_attained G S
  have bound := hi.deletion_bound {t}
  have size : (I ∩ {t}).card ≤ 1 := by
    simpa using Finset.card_le_card (show I ∩ {t} ⊆ {t} from Finset.inter_subset_right)
  have strict : alpha G (S \ {t}) < alpha G S := by
    refine lt_of_le_of_ne (alpha_mono G Finset.sdiff_subset) ?_
    intro eq
    obtain ⟨J, hj, cj⟩ := alpha_attained G (S \ {t})
    have mem := ht.2 J ⟨⟨hj.1.trans Finset.sdiff_subset, hj.2⟩, cj.trans eq⟩
    exact (Finset.mem_sdiff.mp (hj.1 mem)).2 (by simp)
  omega

/-- A single maximum works across all parts and avoids all neighbors of the root. -/
theorem compulsory_contacts (ht : Compulsory G S t) :
    ∃ I, MaximumIndependent G (S \ {t}) I ∧
      (∀ A ∈ parts G (S \ {t}), MaximumIndependent G A (I ∩ A)) ∧
      ∀ c, G.Adj t c → c ∉ I := by
  obtain ⟨J, hj⟩ := alpha_attained G S
  have mem := ht.2 J hj
  have hi : MaximumIndependent G (S \ {t}) (J \ {t}) := by
    refine ⟨hj.1.sdiff _, ?_⟩
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem mem, hj.2,
      alpha_delete_compulsory ht]
    omega
  exact ⟨_, hi, fun _ ha => maximum_on_part hi ha,
    fun c e hc => hj.1.2 t mem c (Finset.mem_sdiff.mp hc).1 e⟩

theorem compulsory_contact_omissible (ht : Compulsory G S t)
    (ha : A ∈ parts G (S \ {t})) (hc : c ∈ A) (e : G.Adj t c) :
    Omissible G A c := by
  obtain ⟨I, _, localMax, away⟩ := compulsory_contacts ht
  exact ⟨hc, I ∩ A, localMax A ha, fun h => away c e (Finset.mem_inter.mp h).1⟩

theorem compulsory_part_card_ge_two (hs : Connected G S) (ht : Compulsory G S t)
    (ha : A ∈ parts G (S \ {t})) : 2 ≤ A.card := by
  obtain ⟨u, hu, v, hv, e⟩ :=
    part_contact hs (Finset.singleton_subset_iff.mpr ht.1) (Finset.singleton_nonempty t) ha
  obtain rfl := Finset.mem_singleton.mp hv
  obtain ⟨_, I, hi, out⟩ := compulsory_contact_omissible ht ha hu e.symm
  have one : Independent G A {u} := by simp [Independent, hu]
  have lower := one.card_le_alpha
  rw [Finset.card_singleton, ← hi.2] at lower
  have upper := Finset.card_le_card (Finset.insert_subset hu hi.1.1)
  rw [Finset.card_insert_of_notMem out] at upper
  omega

end FoolsSolitaire
