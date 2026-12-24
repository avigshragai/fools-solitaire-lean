module

public import LeanPractice.FoolsSolitaire.Induction.Contracts
public import LeanPractice.FoolsSolitaire.Results.FromPaired

/-! # Local score comparisons on edges and paths of length two -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V} {u v r : V}

/-- Jump from r over u into v, then use the ordered pair (u,r). -/
private theorem middle_end (hp : PairBound G D) (e : Edge G D u v)
    (hr : r ∈ D) (ru : G.Adj r u) (rv : r ≠ v) :
    alpha G D ≤ f G D {u} + f G D {v} := by
  have jump := step_single_to_pair (G := G) ⟨hr, e.1, ru⟩ e.2.1 rv e.2.2
  have bound := (pairBound_apply hp e.1 hr ru.ne.symm).2.2.2
  rw [Finset.pair_comm u r] at bound
  exact bound.trans (Nat.add_le_add le_rfl jump.reach.f_le)

theorem letters_edge (hc : Connected G D) (hp : PairBound G D) (e : Edge G D u v) :
    alpha G D ≤ f G D {u} + f G D {v} ∧
    alpha G D ≤ f G D {u} + f G D {u, v} ∧
    alpha G D ≤ f G D {v} + f G D {u, v} := by
  obtain ⟨hu, hv, uv⟩ := e
  refine ⟨?_, (pairBound_apply hp hu hv uv.ne).2.2.2, ?_⟩
  · have sub : ({u, v} : Finset V) ⊆ D :=
      Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
    by_cases eq : ({u, v} : Finset V) = D
    · obtain ⟨one, _, ind⟩ := k2_scores uv
      rw [← eq, ind, one]
      exact Nat.le_add_right _ _
    obtain ⟨x, hx, r, hr, outside, xr⟩ := hc.2 {u, v} sub (by simp) eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx outside
    rcases hx with rfl | rfl
    · exact middle_end hp ⟨hu, hv, uv⟩ hr xr.symm (fun h => outside (.inr h))
    · rw [Nat.add_comm]
      exact middle_end hp ⟨hv, hu, uv.symm⟩ hr xr.symm (fun h => outside (.inl h))
  · rw [Finset.pair_comm u v]
    exact (pairBound_apply hp hv hu uv.ne.symm).2.2.2

theorem letters_distance_two (hp : PairBound G D) (hu : u ∈ D) (hv : v ∈ D)
    (hne : u ≠ v) (hr : r ∈ D) (ur : G.Adj u r) (rv : G.Adj r v) :
    alpha G D ≤ f G D {u} + f G D {v} := by
  have jump := step_single_to_pair (G := G) ⟨hu, hr, ur⟩ hv hne rv
  exact (pairBound_apply hp hu hr ur.ne).2.2.2.trans
    (Nat.add_le_add le_rfl jump.reach.f_le)

theorem low_surplus {a J K : ℕ} (hs : a ≤ J + K) (hl : 2 * J < a) :
    a + 1 ≤ 2 * K := by
  omega

end FoolsSolitaire
