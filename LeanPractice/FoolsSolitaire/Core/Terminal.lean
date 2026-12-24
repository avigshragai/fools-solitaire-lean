module

public import LeanPractice.FoolsSolitaire.Core.Play
public import LeanPractice.FoolsSolitaire.Graph.Independence

/-! # Terminal positions and independent pegs -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S H : Finset V}

theorem Independent.terminal (h : Independent G S (pegs S H)) (valid : WellFormed S H) :
    Terminal G S H := by
  refine ⟨valid, ?_⟩
  rintro p q r ⟨_, hp, hq, _, _, _, _, hpq, _, np, nq, _⟩
  exact h.2 p (Finset.mem_sdiff.mpr ⟨hp, np⟩) q (Finset.mem_sdiff.mpr ⟨hq, nq⟩) hpq

theorem Terminal.independent (h : Terminal G S H) (conn : Connected G S)
    (holes : H.Nonempty) : Independent G S (pegs S H) := by
  classical
  let A := (pegs S H).filter fun q => ∃ p ∈ pegs S H, G.Adj p q
  -- Every board neighbor of a vertex in A is occupied, hence also in A.
  have closed : ∀ q ∈ A, ∀ r ∈ S, G.Adj q r → r ∈ A := by
    intro q hq r hr hqr
    obtain ⟨qpeg, p, ppeg, hpq⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr, ?_⟩, q, qpeg, hqr⟩
    intro hole
    obtain ⟨hp, np⟩ := Finset.mem_sdiff.mp ppeg
    obtain ⟨hqS, nq⟩ := Finset.mem_sdiff.mp qpeg
    exact h.2 p q r ⟨h.1, hp, hqS, hr, hpq.ne, fun e => np (e.symm ▸ hole),
      hqr.ne, hpq, hqr, np, nq, hole⟩
  refine ⟨Finset.sdiff_subset, ?_⟩
  intro u hu v hv huv
  have sub : A ⊆ pegs S H := Finset.filter_subset _ _
  have proper : A ≠ S := by
    obtain ⟨x, hx⟩ := holes
    intro eq
    have hxA : x ∈ A := eq.symm ▸ h.1 hx
    exact (Finset.mem_sdiff.mp (sub hxA)).2 hx
  have nonempty : A.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, u, hu, huv⟩⟩
  obtain ⟨q, hq, r, hr, out, adj⟩ := conn.2 A (sub.trans Finset.sdiff_subset) nonempty proper
  exact out (closed q hq r hr adj)

end FoolsSolitaire
