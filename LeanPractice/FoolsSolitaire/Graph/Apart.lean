module

public import LeanPractice.FoolsSolitaire.Graph.Attachment
public import LeanPractice.FoolsSolitaire.Graph.Exchange

/-! # Splitting a board along connected parts -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} {G : SimpleGraph V} {A B C T : Finset V}

def Apart (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v

theorem apart_symm (h : Apart G A B) : Apart G B A :=
  ⟨h.1.symm, fun v hv u hu e => h.2 u hu v hv e.symm⟩

theorem apart_subset_left (h : Apart G A B) (sub : C ⊆ A) : Apart G C B :=
  ⟨h.1.mono_left sub, fun u hu => h.2 u (sub hu)⟩

theorem apart_subset_right (h : Apart G A B) (sub : C ⊆ B) : Apart G A C :=
  apart_symm (apart_subset_left (apart_symm h) sub)

variable [DecidableEq V]

def off (S : Finset V) (p : V) (M : Finset V) : Finset V :=
  (S \ {p}) \ M

theorem apart_union_left : Apart G (A ∪ B) C ↔ Apart G A C ∧ Apart G B C := by
  constructor
  · exact fun h => ⟨apart_subset_left h Finset.subset_union_left,
      apart_subset_left h Finset.subset_union_right⟩
  rintro ⟨ha, hb⟩
  refine ⟨Finset.disjoint_union_left.mpr ⟨ha.1, hb.1⟩, ?_⟩
  intro u hu
  exact (Finset.mem_union.mp hu).elim (ha.2 u) (hb.2 u)

theorem apart_union_right : Apart G A (B ∪ C) ↔ Apart G A B ∧ Apart G A C := by
  have flip {X Y : Finset V} : Apart G X Y ↔ Apart G Y X := ⟨apart_symm, apart_symm⟩
  rw [flip, apart_union_left, flip (X := B), flip (X := C)]

theorem alpha_apart (h : Apart G A B) : alpha G (A ∪ B) = alpha G A + alpha G B :=
  alpha_add_disjoint h.1 h.2

theorem part_split (ha : A ∈ parts G T) :
    A ⊆ T ∧ T = A ∪ (T \ A) ∧ Apart G A (T \ A) := by
  obtain ⟨_, sub, closed⟩ := mem_parts_iff.mp ha
  refine ⟨sub, (Finset.union_sdiff_of_subset sub).symm, Finset.disjoint_left.mpr ?_, ?_⟩
  · exact fun _ hu hv => (Finset.mem_sdiff.mp hv).2 hu
  intro u hu v hv e
  obtain ⟨ht, out⟩ := Finset.mem_sdiff.mp hv
  exact out (closed u hu v ht e)

private theorem apart_closed (h : Apart G A B) : ClosedOn G (A ∪ B) A := by
  refine ⟨Finset.subset_union_left, ?_⟩
  intro u hu v hv e
  exact (Finset.mem_union.mp hv).resolve_right fun hb => h.2 u hu v hb e

omit [DecidableEq V] in
private theorem part_on_closed (h : ClosedOn G T A) :
    IsPart G A C ↔ IsPart G T C ∧ C ⊆ A := by
  constructor
  · rintro ⟨hc, sub, cl⟩
    exact ⟨⟨hc, sub.trans h.1, fun u hu v hv e =>
      cl u hu v (h.2 u (sub hu) v hv e) e⟩, sub⟩
  · rintro ⟨⟨hc, _, cl⟩, sub⟩
    exact ⟨hc, sub, fun u hu v hv => cl u hu v (h.1 hv)⟩

theorem parts_apart (h : Apart G A B) : parts G (A ∪ B) = parts G A ∪ parts G B := by
  have ca := apart_closed h
  have cb : ClosedOn G (A ∪ B) B := by
    rw [Finset.union_comm]
    exact apart_closed (apart_symm h)
  ext D
  rw [Finset.mem_union, mem_parts_iff, mem_parts_iff, mem_parts_iff,
    part_on_closed ca, part_on_closed cb]
  constructor
  · intro hd
    obtain ⟨x, hx⟩ := hd.1.1
    rcases Finset.mem_union.mp (hd.2.1 hx) with ha | hb
    · exact .inl ⟨hd, connected_subset_closed hd.1 hd.2.1 ca ⟨x, hx, ha⟩⟩
    · exact .inr ⟨hd, connected_subset_closed hd.1 hd.2.1 cb ⟨x, hx, hb⟩⟩
  · exact fun hd => hd.elim And.left And.left

theorem alpha_delete_one (G : SimpleGraph V) (S : Finset V) (p : V) :
    alpha G S ≤ alpha G (S \ {p}) + 1 := by
  obtain ⟨I, hi⟩ := alpha_attained G S
  have bound := hi.deletion_bound {p}
  have size : (I ∩ {p}).card ≤ 1 := by
    simpa using Finset.card_le_card (show I ∩ {p} ⊆ {p} from Finset.inter_subset_right)
  omega

end FoolsSolitaire
