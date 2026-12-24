module

public import LeanPractice.FoolsSolitaire.Core.Score
public import LeanPractice.FoolsSolitaire.Graph.Independence

/-! # The two-vertex case and the single-vacancy bound from P -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x y z : V}

omit [DecidableEq V] in
private theorem neighbor_on_board (hc : Connected G S) (hn : 2 ≤ S.card) (hx : x ∈ S) :
    ∃ y ∈ S, G.Adj x y := by
  have proper : ({x} : Finset V) ≠ S := by
    intro e
    rw [← e, Finset.card_singleton] at hn
    omega
  obtain ⟨u, hu, y, hy, _, adj⟩ := hc.2 {x} (by simp [hx]) (by simp) proper
  rw [Finset.mem_singleton] at hu
  exact ⟨y, hy, hu ▸ adj⟩

private theorem pair_subset_board (hx : x ∈ S) (hy : y ∈ S) : ({x, y} : Finset V) ⊆ S := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact hx
  · exact hy

theorem k2_scores (adj : G.Adj x y) :
    f G {x, y} {x} = 1 ∧ f G {x, y} {x, y} = 0 ∧ alpha G {x, y} = 1 := by
  have valid : WellFormed {x, y} {x} := by simp [WellFormed]
  have term : Terminal G {x, y} {x} := by
    refine ⟨valid, ?_⟩
    intro p q r h
    obtain ⟨_, hp, hq, _, ne, _, _, _, _, np, nq, _⟩ := h
    grind
  refine ⟨?_, f_all_holes _ _, le_antisymm (alpha_le ?_) ?_⟩
  · rw [term.f_eq, pegs, Finset.card_sdiff_of_subset valid, Finset.card_pair adj.ne,
      Finset.card_singleton]
  · intro I hi
    have lt := Finset.card_lt_card (show I ⊂ ({x, y} : Finset V) from
      ⟨hi.1, fun sub => hi.2 x (sub (by simp)) y (sub (by simp)) adj⟩)
    rw [Finset.card_pair adj.ne] at lt
    omega
  · have hi : Independent G {x, y} {x} := by simp [Independent]
    simpa using hi.card_le_alpha

theorem P_of_card_two (hc : Connected G S) (hn : S.card = 2)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : P G S x y := by
  obtain ⟨z, hz, adj⟩ := neighbor_on_board hc hn.ge hx
  have eq : ({x, y} : Finset V) = S :=
    Finset.eq_of_subset_of_card_le (pair_subset_board hx hy) (by rw [hn, Finset.card_pair ne])
  rw [← eq, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact (adj.ne rfl).elim
  refine ⟨hx, hy, ne, ?_⟩
  obtain ⟨one, zero, ind⟩ := k2_scores adj
  rw [← eq, one, zero, ind]

theorem step_single_to_pair (e : Edge G S x y) (hz : z ∈ S)
    (xz : x ≠ z) (yz : G.Adj y z) : Step G S {z} {x, y} := by
  obtain ⟨hx, hy, xy⟩ := e
  exact ⟨x, y, z, ⟨by simp [WellFormed, hz], hx, hy, hz, xy.ne, xz, yz.ne, xy, yz,
    by simp [xz], by simp [yz.ne], by simp⟩, by simp [jump_eq]⟩

/-- Either endpoint can serve as the middle vertex of the jump. -/
theorem Edge.exists_single_step (e : Edge G S x y) (hc : Connected G S)
    (hn : 3 ≤ S.card) : ∃ z ∈ S, Step G S {z} {x, y} := by
  obtain ⟨hx, hy, xy⟩ := e
  have proper : ({x, y} : Finset V) ≠ S := by
    intro eq
    rw [← eq, Finset.card_pair xy.ne] at hn
    omega
  obtain ⟨u, hu, z, hz, outside, adj⟩ :=
    hc.2 {x, y} (pair_subset_board hx hy) (by simp) proper
  refine ⟨z, hz, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu outside
  rcases hu with rfl | rfl
  · rw [Finset.pair_comm]
    exact step_single_to_pair ⟨hy, hx, xy.symm⟩ hz (fun h => outside (.inr h.symm)) adj
  · exact step_single_to_pair ⟨hx, hy, xy⟩ hz (fun h => outside (.inl h.symm)) adj

theorem alpha_le_two_mul_F_of_P (hc : Connected G S) (hn : 2 ≤ S.card)
    (paired : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P G S x y) :
    alpha G S ≤ 2 * F G S := by
  obtain ⟨x, hx⟩ := hc.1
  obtain ⟨y, hy, adj⟩ := neighbor_on_board hc hn hx
  have single := f_le_F G hx
  by_cases two : S.card = 2
  · have eq : ({x, y} : Finset V) = S :=
      Finset.eq_of_subset_of_card_le (pair_subset_board hx hy)
        (by rw [two, Finset.card_pair adj.ne])
    obtain ⟨one, _, ind⟩ := k2_scores adj
    rw [eq] at one ind
    omega
  have edge : Edge G S x y := ⟨hx, hy, adj⟩
  obtain ⟨z, hz, step⟩ := edge.exists_single_step hc (by omega)
  have pair := step.reach.f_le.trans (f_le_F G hz)
  rw [two_mul]
  exact (paired x hx y hy adj.ne).2.2.2.trans (Nat.add_le_add single pair)

end FoolsSolitaire
