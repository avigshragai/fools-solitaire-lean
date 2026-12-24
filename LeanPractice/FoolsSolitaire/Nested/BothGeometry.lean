module

public import LeanPractice.FoolsSolitaire.Nested.Orientation

/-! # Geometry when both orientations are good -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B E C : Finset V} {s t y : V}

private theorem side_inside (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (r : Wing G S t s y E C) : S \ A ⊆ E := by
  have sub := (part_split l.part).1
  have ht := l.ht
  have hs := h.hs
  exact connected_subset_closed (wing_side h l).1 (by grind)
    (mem_parts_iff.mp r.part).2 ⟨s, by grind, r.ht⟩

private theorem side_endpoint (l : Wing G S s t y A B)
    {u v : V} (hu : u ∈ S \ A) (hv : v ∈ A) (e : G.Adj u v) : u = s := by
  by_contra ne
  exact (Finset.mem_sdiff.mp hu).2 ((mem_parts_iff.mp l.part).2.2 v hv u
    (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, by simp [ne]⟩) e.symm)

private theorem side_contact (l : Wing G S s t y A B) (r : Wing G S t s y E C)
    {u v : V} (hu : u ∈ S \ A) (hv : v ∈ A ∩ E) (e : G.Adj u v) :
    u = s ∧ v = y := by
  obtain ⟨va, ve⟩ := Finset.mem_inter.mp hv
  obtain rfl := side_endpoint l hu va e
  exact ⟨rfl, (l.contact v va e).resolve_left fun eq =>
    (Finset.mem_sdiff.mp ((part_split r.part).1 ve)).2 (Finset.mem_singleton.mpr eq)⟩

-- A component of the intersection has to leave through the same contact in E.
private theorem middle_contact (l : Wing G S s t y A B) (r : Wing G S t s y E C)
    {D : Finset V} (sub : D ⊆ A ∩ E) (ne : D.Nonempty)
    (closed : ClosedOn G (A ∩ E) D) : y ∈ D ∧ G.Adj s y := by
  obtain ⟨ce, es, _⟩ := mem_parts_iff.mp r.part
  have asub := (part_split l.part).1
  have se := r.ht
  obtain ⟨v, vd, u, ue, out, vu⟩ := ce.2 D (sub.trans Finset.inter_subset_right) ne (by grind)
  have ua : u ∉ A := fun a => out (closed.2 v vd u (Finset.mem_inter.mpr ⟨a, ue⟩) vu)
  have us := (Finset.mem_sdiff.mp (es ue)).1
  obtain ⟨rfl, rfl⟩ := side_contact l r (Finset.mem_sdiff.mpr ⟨us, ua⟩) (sub vd) vu.symm
  exact ⟨vd, vu.symm⟩

private theorem middle_edge (l : Wing G S s t y A B) (r : Wing G S t s y E C) :
    G.Adj s y :=
  (middle_contact l r (Finset.Subset.refl _) ⟨y, Finset.mem_inter.mpr ⟨l.hy, r.hy⟩⟩
    ⟨Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩).2

theorem both_layout (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (r : Wing G S t s y E C) :
    S = (S \ A) ∪ (S \ E) ∪ (A ∩ E) ∧
    Disjoint (S \ A) (S \ E) ∧ Disjoint (S \ A) (A ∩ E) ∧ Disjoint (S \ E) (A ∩ E) ∧
    Connected G (S \ A) ∧ Connected G (S \ E) ∧ Connected G (A ∩ E) ∧
    y ∈ A ∩ E ∧ G.Adj s y ∧ G.Adj t y ∧
    (∀ u ∈ S \ A, ∀ v ∈ S \ E, G.Adj u v → u = s ∧ v = t) ∧
    (∀ u ∈ S \ A, ∀ v ∈ A ∩ E, G.Adj u v → u = s ∧ v = y) ∧
    (∀ u ∈ S \ E, ∀ v ∈ A ∩ E, G.Adj u v → u = t ∧ v = y) := by
  have left := side_inside h l r
  have right := side_inside (badQ_swap h) r l
  have sub := (part_split l.part).1.trans Finset.sdiff_subset
  have ym : y ∈ A ∩ E := Finset.mem_inter.mpr ⟨l.hy, r.hy⟩
  refine ⟨by grind, Finset.disjoint_left.mpr (by grind), Finset.disjoint_left.mpr (by grind),
    Finset.disjoint_left.mpr (by grind), (wing_side h l).1, (wing_side (badQ_swap h) r).1,
    ?_, ym, middle_edge l r, middle_edge r l, ?_, fun _ hu _ hv => side_contact l r hu hv, ?_⟩
  · obtain ⟨D, hd, yd⟩ := part_exists G ym
    obtain ⟨cd, cl⟩ := mem_parts_iff.mp hd
    have eq : D = A ∩ E := by
      apply Finset.Subset.antisymm cl.1
      intro x hx
      obtain ⟨F, hf, xf⟩ := part_exists G hx
      obtain ⟨cf, cf'⟩ := mem_parts_iff.mp hf
      have yf := (middle_contact l r cf'.1 cf.1 cf').1
      exact connected_subset_closed cf cf'.1 cl ⟨y, yf, yd⟩ xf
    rwa [← eq]
  · intro u hu v hv e
    exact ⟨side_endpoint l hu (right hv) e, side_endpoint r hv (left hu) e.symm⟩
  · intro u hu v hv
    exact side_contact r l hu (by rwa [Finset.inter_comm])

theorem both_alpha (h : BadQ G S s t y) (l : Wing G S s t y A B)
    (r : Wing G S t s y E C) :
    alpha G S = alpha G ((S \ A) \ {s}) + alpha G ((S \ E) \ {t}) + alpha G (A ∩ E) := by
  have left := side_inside h l r
  have right := side_inside (badQ_swap h) r l
  have asub := (part_split l.part).1
  have esub := (part_split r.part).1
  have sepS : Apart G ((S \ A) \ {s}) A :=
    apart_subset_left (apart_symm (part_split l.part).2.2) (by grind)
  have sepT : Apart G ((S \ E) \ {t}) E :=
    apart_subset_left (apart_symm (part_split r.part).2.2) (by grind)
  have split : S \ {s,t} = ((S \ A) \ {s}) ∪ ((S \ E) \ {t}) ∪ (A ∩ E) := by grind
  rw [← (wings_avoid l r).2, split, alpha_apart (apart_union_left.mpr
    ⟨apart_subset_right sepS Finset.inter_subset_left,
     apart_subset_right sepT Finset.inter_subset_right⟩),
    alpha_apart (apart_subset_right sepS (Finset.sdiff_subset.trans right))]

end FoolsSolitaire
