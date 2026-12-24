module

public import LeanPractice.FoolsSolitaire.Core.Model
public import Mathlib.Data.Finset.Card

/-! # Maximum independent sets and vertex deletion on finite boards -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} {G : SimpleGraph V} {S T I : Finset V} {x y : V}

def MaximumIndependent (G : SimpleGraph V) (S I : Finset V) : Prop :=
  Independent G S I ∧ I.card = alpha G S

def Omissible (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ ∃ I, MaximumIndependent G S I ∧ x ∉ I

def Compulsory (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ ∀ I, MaximumIndependent G S I → x ∈ I

theorem compulsory_iff (hx : x ∈ S) : Compulsory G S x ↔ ¬ Omissible G S x := by
  simp [Compulsory, Omissible, hx]

theorem alpha_attained (G : SimpleGraph V) (S : Finset V) :
    ∃ I, MaximumIndependent G S I := by
  classical
  let counts := (Finset.range (S.card + 1)).filter
    (fun n => ∃ I, Independent G S I ∧ I.card = n)
  have h : 0 ∈ counts := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ∅, by simp [Independent], rfl⟩
  obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup counts ⟨0, h⟩ id
  change alpha G S = n at he
  obtain ⟨I, hi, hc⟩ := (Finset.mem_filter.mp hn).2
  exact ⟨I, hi, hc.trans he.symm⟩

theorem Independent.card_le_alpha (h : Independent G S I) : I.card ≤ alpha G S := by
  classical
  unfold alpha maxCount
  exact Finset.le_sup (f := id) (b := I.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card h.1)), I, h, rfl⟩)

theorem alpha_le {n : ℕ} (h : ∀ I, Independent G S I → I.card ≤ n) :
    alpha G S ≤ n := by
  obtain ⟨I, hi, hc⟩ := alpha_attained G S
  exact hc ▸ h I hi

theorem alpha_mono (G : SimpleGraph V) (h : T ⊆ S) : alpha G T ≤ alpha G S :=
  alpha_le fun _ hi => Independent.card_le_alpha ⟨hi.1.trans h, hi.2⟩

theorem Edge.omissible_or (h : Edge G S x y) : Omissible G S x ∨ Omissible G S y := by
  obtain ⟨I, hi⟩ := alpha_attained G S
  by_cases hx : x ∈ I
  · exact Or.inr ⟨h.2.1, I, hi, fun hy => hi.1.2 x hx y hy h.2.2⟩
  · exact Or.inl ⟨h.1, I, hi, hx⟩

variable [DecidableEq V]

theorem Independent.restrict (h : Independent G S I) (T : Finset V) :
    Independent G T (I ∩ T) :=
  ⟨Finset.inter_subset_right, fun u hu v hv =>
    h.2 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1⟩

theorem Independent.sdiff (h : Independent G S I) (Z : Finset V) :
    Independent G (S \ Z) (I \ Z) :=
  ⟨Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl Z), fun u hu v hv =>
    h.2 u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1⟩

/-- Count all losses against the same maximum independent set. -/
theorem MaximumIndependent.deletion_bound (h : MaximumIndependent G S I) (Z : Finset V) :
    alpha G S - (I ∩ Z).card ≤ alpha G (S \ Z) := by
  rw [← h.2, Finset.inter_comm, ← Finset.card_sdiff]
  exact (h.1.sdiff Z).card_le_alpha

theorem Omissible.alpha_sdiff (h : Omissible G S x) :
    alpha G (S \ {x}) = alpha G S := by
  obtain ⟨_, I, hi, hx⟩ := h
  refine le_antisymm (alpha_mono G Finset.sdiff_subset) ?_
  have hb := (hi.1.sdiff {x}).card_le_alpha
  have hd : Disjoint I ({x} : Finset V) := by simp [hx]
  rw [Finset.sdiff_eq_self_of_disjoint hd, hi.2] at hb
  exact hb

theorem alpha_le_delete_pair_add_one (h : Omissible G S x ∨ Omissible G S y) :
    alpha G S ≤ alpha G (S \ {x, y}) + 1 := by
  obtain ⟨I, hi, z, hz⟩ : ∃ I, MaximumIndependent G S I ∧
      ∃ z, I ∩ ({x, y} : Finset V) ⊆ {z} := by
    rcases h with ⟨_, I, hi, hx⟩ | ⟨_, I, hi, hy⟩
    · exact ⟨I, hi, y, by grind⟩
    · exact ⟨I, hi, x, by grind⟩
  have hc := Finset.card_le_card hz
  rw [Finset.card_singleton] at hc
  have hb := hi.deletion_bound {x, y}
  omega

end FoolsSolitaire
