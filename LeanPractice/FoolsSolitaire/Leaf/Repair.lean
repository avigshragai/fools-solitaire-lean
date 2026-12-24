module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Finishing a play with a vacant leaf -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S I K : Finset V} {x s : V} {n : ℕ}

theorem leaf_layout (conn : Connected G S) (leaf : LeafAt G S x s) :
    RootedAt G s (S \ {x, s}) ∧ Apart G {x} (S \ {x, s}) ∧
    S = insert x (insert s (S \ {x, s})) ∧ alpha G S = 1 + alpha G (S \ {x, s}) := by
  obtain ⟨hx, hs, xs⟩ := leaf.1
  have del : insert s (S \ {x, s}) = S \ {x} := by
    have := xs.ne
    ext
    grind
  refine ⟨⟨by simp, del.symm ▸ leaf_delete_connected conn leaf⟩,
    ⟨by simp, ?_⟩, ?_, alpha_leaf_exchange leaf⟩
  · intro u hu v hv e
    obtain rfl := Finset.mem_singleton.mp hu
    obtain ⟨h, out⟩ := Finset.mem_sdiff.mp hv
    exact out (by simp [leaf.2 v h e])
  · rw [del]
    ext
    grind

theorem leaf_repair (leaf : LeafAt G S x s) (play : Reach G S I K) (vac : x ∈ K)
    (ind : Independent G (S \ {x, s}) (pegs (S \ {x, s}) K)) :
    (pegs (S \ {x, s}) K).card ≤ f G S I := by
  have sub : pegs (S \ {x, s}) K ⊆ pegs S K := by
    unfold pegs
    grind
  have inside : ∀ u ∈ pegs S K, u ≠ s → u ∈ pegs (S \ {x, s}) K := by
    unfold pegs
    grind
  by_cases conflict : ∃ r ∈ pegs S K, s ∈ pegs S K ∧ G.Adj r s
  · obtain ⟨r, hr, hs, rs⟩ := conflict
    obtain ⟨hrS, hrK⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hsS, hsK⟩ := Finset.mem_sdiff.mp hs
    have step : Step G S K (jump K r s x) :=
      opening_step rs leaf.1.2.2.symm hrS hsS play.wellFormed.2 hrK hsK vac rfl
    have final : Independent G S (pegs S (jump K r s x)) := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro u hu v hv e
      simp only [pegs, jump, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hu hv
      have ux : u ≠ x := by
        rintro rfl
        exact hv.2 (Or.inr (Or.inl (leaf.2 v hv.1 e)))
      have vx : v ≠ x := by
        rintro rfl
        exact hu.2 (Or.inr (Or.inl (leaf.2 u hu.1 e.symm)))
      exact ind.2 u (inside u (by unfold pegs; grind) (by grind))
        v (inside v (by unfold pegs; grind) (by grind)) e
    have count := Finset.card_le_card (Finset.insert_subset hs sub)
    rw [Finset.card_insert_of_notMem (by simp [pegs] : s ∉ pegs (S \ {x, s}) K),
      ← step.card_pegs] at count
    exact (Nat.le_of_succ_le_succ count).trans
      (Finish.le_f ⟨play.tail step, final.terminal step.wellFormed.2⟩)
  · have final : Independent G S (pegs S K) := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro u hu v hv e
      have us : u ≠ s := by
        rintro rfl
        exact conflict ⟨v, hv, hu, e.symm⟩
      have vs : v ≠ s := by
        rintro rfl
        exact conflict ⟨u, hu, hv, e⟩
      exact ind.2 u (inside u hu us) v (inside v hv vs) e
    exact (Finset.card_le_card sub).trans (Finish.le_f ⟨play, final.terminal play.wellFormed.2⟩)

theorem leaf_repair_earn (leaf : LeafAt G S x s) (play : Reach G S I K) (vac : x ∈ K)
    (earn : Earn G (S \ {x, s}) (K ∩ (S \ {x, s})) n) :
    n ≤ 2 * f G S I := by
  let H := S \ {x, s}
  obtain ⟨L, localPlay, ind, score⟩ := earn
  have lifted := play.trans (localPlay.lift Finset.sdiff_subset play.wellFormed.2)
  have hole : x ∈ (K \ H) ∪ L := by simp [H, vac]
  have eq : pegs H ((K \ H) ∪ L) = pegs H L := by
    ext
    unfold pegs
    grind
  have bound := leaf_repair leaf lifted hole (eq.symm ▸ ind)
  rw [eq] at bound
  exact score.trans (Nat.mul_le_mul_left 2 bound)

end FoolsSolitaire
