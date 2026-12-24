module

public import LeanPractice.FoolsSolitaire.Core.Earn

/-! # Repairing an occupied two-vertex tail -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B H K T : Finset V} {x z u v : V}

private theorem isolated_insert (ind : Independent G B T) (sub : insert x T ⊆ S)
    (iso : ∀ a ∈ T, ¬ G.Adj x a) : Independent G S (insert x T) := by
  refine ⟨sub, ?_⟩
  intro a ha b hb adj
  rcases Finset.mem_insert.mp ha with rfl | haT <;>
    rcases Finset.mem_insert.mp hb with rfl | hbT
  · exact adj.ne rfl
  · exact iso _ hbT adj
  · exact iso _ haT adj.symm
  · exact ind.2 _ haT _ hbT adj

-- After pqr, a conflict at r can be cleared by jumping back to q.
private theorem repair_jump {p q r : V} (play : Reach G S H K)
    (first : Legal G S K p q r)
    (rest : pegs S (jump K p q r) = insert r T)
    (ind : Independent G S T) (safe : ∀ a ∈ T, ¬ G.Adj q a) :
    (pegs S K).card ≤ f G S H + 2 := by
  have next := play.tail first.step
  have count := first.step.card_pegs
  obtain ⟨_, _, hq, hr, _, pr, qr, _, edge, _⟩ := first
  by_cases conflict : ∃ a ∈ T, G.Adj a r
  · obtain ⟨a, ha, ar⟩ := conflict
    have peg : a ∈ pegs S (jump K p q r) := by rw [rest]; simp [ha]
    obtain ⟨has, occ⟩ := Finset.mem_sdiff.mp peg
    have second : Legal G S (jump K p q r) a r q :=
      ⟨next.wellFormed.2, has, hr, hq, ar.ne, by grind [jump], qr.symm,
        ar, edge.symm, occ, by simp [jump, pr.symm, qr.symm], by simp [jump]⟩
    have last := next.tail second.step
    have final : Independent G S (pegs S (jump (jump K p q r) a r q)) := by
      have sub : insert q T ⊆ S := Finset.insert_subset_iff.mpr ⟨hq, ind.1⟩
      have keep : pegs S (jump (jump K p q r) a r q) ⊆ insert q T := by
        intro b hb
        by_cases eq : b = q
        · exact Finset.mem_insert.mpr (.inl eq)
        obtain ⟨bs, free⟩ := Finset.mem_sdiff.mp hb
        rw [jump, Finset.mem_insert, not_or, Finset.mem_insert, not_or,
          Finset.mem_erase] at free
        have before : b ∈ pegs S (jump K p q r) :=
          Finset.mem_sdiff.mpr ⟨bs, fun h => free.2.2 ⟨eq, h⟩⟩
        rw [rest] at before
        exact Finset.mem_insert.mpr (.inr ((Finset.mem_insert.mp before).resolve_left free.2.1))
      exact ⟨Finset.sdiff_subset, fun _ hi _ hj =>
        (isolated_insert ind sub safe).2 _ (keep hi) _ (keep hj)⟩
    have score := (show Finish G S H _ from ⟨last, final.terminal last.wellFormed.2⟩).le_f
    have loss := second.step.card_pegs
    omega
  · have final : Independent G S (pegs S (jump K p q r)) := by
      rw [rest]
      exact isolated_insert ind (Finset.insert_subset_iff.mpr ⟨hr, ind.1⟩)
        fun a ha h => conflict ⟨a, ha, h.symm⟩
    have score := (show Finish G S H _ from ⟨next, final.terminal next.wellFormed.2⟩).le_f
    omega

theorem repair_leaf_tail (board : S = insert z (insert x B)) (xz : x ≠ z)
    (hx : x ∉ B) (hz : z ∉ B) (zx : G.Adj z x) (leaf : ∀ a ∈ B, ¬ G.Adj z a)
    (xu : G.Adj x u) (unique : ∀ a ∈ B, G.Adj x a → a = u)
    (uv : Edge G B u v) (play : Reach G S H K) (holes : K ⊆ B)
    (ind : Independent G B (pegs B K)) : (pegs B K).card ≤ f G S H := by
  obtain ⟨hu, hv, edge⟩ := uv
  have start : pegs S K = insert z (insert x (pegs B K)) := by unfold pegs; grind
  have count : (pegs S K).card = (pegs B K).card + 2 := by
    rw [start, Finset.card_insert_of_notMem (by unfold pegs; grind),
      Finset.card_insert_of_notMem (by unfold pegs; grind)]
  suffices (pegs S K).card ≤ f G S H + 2 by omega
  by_cases vacant : u ∈ K
  · have first : Legal G S K z x u :=
      ⟨play.wellFormed.2, by grind, by grind, by grind, xz.symm, by grind,
        xu.ne, zx, xu, by grind, by grind, vacant⟩
    refine repair_jump (T := pegs B K) play first ?_ ⟨ind.1.trans (by grind), ind.2⟩ ?_
    · unfold pegs jump
      grind
    · intro a ha adj
      exact (Finset.mem_sdiff.mp ha).2 ((unique a (ind.1 ha) adj).symm ▸ vacant)
  · have occ : u ∈ pegs B K := Finset.mem_sdiff.mpr ⟨hu, vacant⟩
    have empty : v ∈ K := by
      by_contra h
      exact ind.2 u occ v (Finset.mem_sdiff.mpr ⟨hv, h⟩) edge
    have first : Legal G S K x u v :=
      ⟨play.wellFormed.2, by grind, by grind, by grind, xu.ne, by grind,
        edge.ne, xu, edge, by grind, vacant, empty⟩
    have base : Independent G S (insert z (pegs B K)) :=
      isolated_insert ind (by unfold pegs; grind) fun a ha => leaf a (ind.1 ha)
    refine repair_jump (T := (insert z (pegs B K)).erase u) play first ?_ ?_ ?_
    · unfold pegs jump
      grind
    · exact ⟨(Finset.erase_subset _ _).trans base.1, fun _ ha _ hb =>
        base.2 _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb)⟩
    · exact fun a ha => base.2 u (Finset.mem_insert_of_mem occ) a (Finset.mem_of_mem_erase ha)

end FoolsSolitaire
