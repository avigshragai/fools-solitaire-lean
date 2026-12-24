module

public import LeanPractice.FoolsSolitaire.Graph.Partition
public import LeanPractice.FoolsSolitaire.Branch.Join

/-! # Cuts and occupied continuation on a connected board -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} {G : SimpleGraph V} {M A : Finset V} {x y : V}

theorem closed_eq_of_connected (hM : Connected G M) (hA : ClosedOn G M A)
    (hne : A.Nonempty) : A = M := by
  by_contra hproper
  obtain ⟨u, hu, v, hv, hvA, huv⟩ := hM.2 A hA.1 hne hproper
  exact hvA (hA.2 u hu v hv huv)

theorem connected_link (hM : Connected G M) (_hx : x ∈ M) (hy : y ∈ M) :
    ∀ A : Finset V, A ⊆ M → x ∈ A →
      (∀ u ∈ A, ∀ v ∈ M, G.Adj u v → v ∈ A) → y ∈ A := by
  intro A sub hxA closed
  rw [closed_eq_of_connected hM ⟨sub, closed⟩ ⟨x, hxA⟩]
  exact hy

theorem connected_neighbor (hM : Connected G M) (hn : 2 ≤ M.card) (hx : x ∈ M) :
    ∃ y ∈ M, G.Adj x y := by
  have proper : ({x} : Finset V) ≠ M := by
    intro heq
    simp [← heq] at hn
  obtain ⟨u, hu, y, hy, _, adj⟩ :=
    hM.2 {x} (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x) proper
  exact ⟨y, hy, Finset.mem_singleton.mp hu ▸ adj⟩

variable [DecidableEq V] {B H : Finset V} {c : V} {k : ℕ}

theorem join_occupied_connected (play : Reach G (insert x B) {x} H)
    (ox : x ∉ H) (vc : c ∈ H) (ind : Independent G B (pegs B H))
    (count : k ≤ (pegs B H).card) (d : Disjoint B M) (hx : x ∈ M)
    (hy : y ∈ M) (xy : x ≠ y) (hM : Connected G M)
    (cut : ∀ u ∈ B, ∀ v ∈ M, G.Adj u v → u = c ∧ v = x) :
    k + f G M {y} ≤ f G (B ∪ M) {x,y} :=
  play.join_occupied ox vc ind count d hx hy xy (connected_link hM hx hy) cut

end FoolsSolitaire
