module

public import LeanPractice.FoolsSolitaire.Core.Model
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union

/-! # Connected parts of an active board -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} {G : SimpleGraph V} {S A D : Finset V} {x : V}

def ClosedOn (G : SimpleGraph V) (S A : Finset V) : Prop :=
  A ⊆ S ∧ ∀ u ∈ A, ∀ v ∈ S, G.Adj u v → v ∈ A

def IsPart (G : SimpleGraph V) (S A : Finset V) : Prop :=
  Connected G A ∧ ClosedOn G S A

noncomputable def parts (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter (IsPart G S)

def carrier [DecidableEq V] (C : Finset (Finset V)) : Finset V :=
  C.biUnion id

def Separated (G : SimpleGraph V) (C : Finset (Finset V)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B →
    Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v

def LeafAt (G : SimpleGraph V) (S : Finset V) (c t : V) : Prop :=
  Edge G S c t ∧ ∀ v ∈ S, G.Adj c v → v = t

@[simp]
theorem mem_parts_iff : A ∈ parts G S ↔ IsPart G S A := by
  classical
  unfold parts
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

theorem part_exists (G : SimpleGraph V) (hx : x ∈ S) :
    ∃ A ∈ parts G S, x ∈ A := by
  classical
  let candidates := S.powerset.filter (fun B => ClosedOn G S B ∧ x ∈ B)
  have mem {B : Finset V} (hB : ClosedOn G S B) (hxB : x ∈ B) : B ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1, hB, hxB⟩
  have hS : ClosedOn G S S := ⟨Finset.Subset.refl S, fun _ _ _ hv _ => hv⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image candidates Finset.card ⟨S, mem hS hx⟩
  obtain ⟨_, hclosed, hxA⟩ := Finset.mem_filter.mp hA
  have smaller {B : Finset V} (hlt : B ⊂ A) (hxB : x ∈ B) (hB : ClosedOn G S B) :
      False :=
    (Nat.not_lt_of_ge (hmin B (mem hB hxB))) (Finset.card_lt_card hlt)
  refine ⟨A, mem_parts_iff.mpr ⟨⟨⟨x, hxA⟩, ?_⟩, hclosed⟩, hxA⟩
  intro B hBA hne hproper
  by_contra hcut
  -- Without a crossing edge, the side containing x is closed in S.
  by_cases hxB : x ∈ B
  · refine smaller (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hproper⟩) hxB
      ⟨fun _ hu => hclosed.1 (hBA hu), ?_⟩
    intro u hu v hv huv
    by_contra hvB
    exact hcut ⟨u, hu, v, hclosed.2 u (hBA hu) v hv huv, hvB, huv⟩
  · refine smaller (Finset.sdiff_ssubset hBA hne) (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
      ⟨fun _ hu => hclosed.1 (Finset.mem_sdiff.mp hu).1, ?_⟩
    intro u hu v hv huv
    obtain ⟨huA, huB⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨hclosed.2 u huA v hv huv,
      fun hvB => hcut ⟨v, hvB, u, huA, huB, huv.symm⟩⟩

theorem connected_subset_closed (hD : Connected G D) (hDS : D ⊆ S)
    (hA : ClosedOn G S A) (hmeet : ∃ x ∈ D, x ∈ A) : D ⊆ A := by
  classical
  obtain ⟨x, hxD, hxA⟩ := hmeet
  have heq : D ∩ A = D := by
    by_contra hne
    obtain ⟨u, hu, v, hv, hnot, huv⟩ := hD.2 (D ∩ A) Finset.inter_subset_left
      ⟨x, Finset.mem_inter.mpr ⟨hxD, hxA⟩⟩ hne
    exact hnot (Finset.mem_inter.mpr ⟨hv, hA.2 u (Finset.mem_inter.mp hu).2 v (hDS hv) huv⟩)
  exact heq ▸ (show D ∩ A ⊆ A from Finset.inter_subset_right)

end FoolsSolitaire
