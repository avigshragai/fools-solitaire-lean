module

public import LeanPractice.FoolsSolitaire.Graph.Apart

/-! # Connected boards rooted at a deleted vertex -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V}
  {S D A B M : Finset V}

def RootedAt (G : SimpleGraph V) (p : V) (D : Finset V) : Prop :=
  p ∉ D ∧ Connected G (insert p D)

theorem rooted_iff :
    RootedAt G p D ↔ p ∉ D ∧ ∀ A ∈ parts G D, ∃ u ∈ A, G.Adj p u := by
  constructor
  · rintro ⟨hp, conn⟩
    refine ⟨hp, ?_⟩
    intro A ha
    have del : insert p D \ {p} = D := by
      ext x
      by_cases h : x = p <;> simp [h, hp]
    have hroot : p ∈ insert p D := Finset.mem_insert_self _ _
    obtain ⟨u, hu, v, hv, e⟩ := part_contact conn (Finset.singleton_subset_iff.mpr hroot)
      (Finset.singleton_nonempty p) (show A ∈ parts G (insert p D \ {p}) by rwa [del])
    exact ⟨u, hu, Finset.mem_singleton.mp hv ▸ e.symm⟩
  rintro ⟨hp, touch⟩
  have root : p ∈ insert p D := Finset.mem_insert_self _ _
  refine ⟨hp, ⟨p, root⟩, ?_⟩
  rintro C sub ⟨x, hx⟩ proper
  by_contra cut
  have closed : ClosedOn G (insert p D) C := by
    refine ⟨sub, ?_⟩
    intro u hu v hv e
    by_contra out
    exact cut ⟨u, hu, v, hv, out, e⟩
  have spread {A : Finset V} (ha : A ∈ parts G D) (meet : ∃ y ∈ A, y ∈ C) : A ⊆ C := by
    obtain ⟨ca, sa, _⟩ := mem_parts_iff.mp ha
    exact connected_subset_closed ca (sa.trans (Finset.subset_insert _ _)) closed meet
  have pc : p ∈ C := by
    rcases Finset.mem_insert.mp (sub hx) with rfl | xd
    · exact hx
    obtain ⟨A, ha, xa⟩ := part_exists G xd
    obtain ⟨u, hu, e⟩ := touch A ha
    exact closed.2 u (spread ha ⟨x, xa, hx⟩ hu) p root e.symm
  apply proper
  refine Finset.Subset.antisymm sub ?_
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | yd
  · exact pc
  obtain ⟨A, ha, ya⟩ := part_exists G yd
  obtain ⟨u, hu, e⟩ := touch A ha
  have ud := (mem_parts_iff.mp ha).2.1 hu
  exact spread ha ⟨u, hu, closed.2 p pc u (Finset.mem_insert_of_mem ud) e⟩ ya

theorem rooted_peel (h : RootedAt G p D) (sep : Apart G A B) (eq : D = A ∪ B) :
    RootedAt G p A ∧ RootedAt G p B := by
  rw [eq, rooted_iff, parts_apart sep] at h
  exact ⟨rooted_iff.mpr ⟨fun ha => h.1 (Finset.mem_union_left _ ha),
      fun _ ha => h.2 _ (Finset.mem_union_left _ ha)⟩,
    rooted_iff.mpr ⟨fun hb => h.1 (Finset.mem_union_right _ hb),
      fun _ hb => h.2 _ (Finset.mem_union_right _ hb)⟩⟩

theorem rooted_split (conn : Connected G S) (hp : p ∈ S) (hm : M ∈ parts G (S \ {p})) :
    S = insert p (M ∪ off S p M) ∧ Apart G M (off S p M) ∧
      RootedAt G p M ∧ RootedAt G p (off S p M) := by
  obtain ⟨_, eq, sep⟩ := part_split hm
  have restore : insert p (S \ {p}) = S := by
    ext x
    by_cases h : x = p <;> simp [h, hp]
  have h : RootedAt G p (S \ {p}) := ⟨by simp, by rwa [restore]⟩
  exact ⟨restore.symm.trans (congrArg (fun T => insert p T) eq), sep, rooted_peel h sep eq⟩

theorem rooted_pair (h : RootedAt G p D) (ha : A ∈ parts G D) (size : 2 ≤ A.card) :
    ∃ u v, G.Adj p u ∧ Edge G A u v := by
  obtain ⟨u, hu, e⟩ := (rooted_iff.mp h).2 A ha
  obtain ⟨v, hv, f⟩ := connected_neighbor (mem_parts_iff.mp ha).1 size hu
  exact ⟨u, v, e, hu, hv, f⟩

end FoolsSolitaire
