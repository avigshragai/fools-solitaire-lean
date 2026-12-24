module

public import LeanPractice.FoolsSolitaire.Bridges.Setup

/-! # Baseline scores for openings at bridges -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y : V}

theorem bridge_counts (ctx : BridgeCase G S x y A) :
    (largeParts G (S \ {x})).card =
      if 2 ≤ A.card then (largeParts G (off S x A)).card + 1
      else (largeParts G (off S x A)).card := by
  obtain ⟨split, sep, _⟩ := bridge_layout ctx
  have conn := (mem_parts_iff.mp ctx.part).1
  have single : parts G A = {A} := by
    ext B
    rw [Finset.mem_singleton, mem_parts_iff]
    constructor
    · rintro ⟨⟨⟨u, hu⟩, _⟩, closed⟩
      exact Finset.Subset.antisymm closed.1
        (connected_subset_closed conn (Finset.Subset.refl _) closed ⟨u, closed.1 hu, hu⟩)
    · rintro rfl
      exact ⟨conn, Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩
  have out : A ∉ parts G (off S x A) := fun h =>
    Finset.disjoint_left.mp sep.1 ctx.mark ((mem_parts_iff.mp h).2.1 ctx.mark)
  have eq := congrArg (parts G) split
  rw [parts_apart sep, single, Finset.singleton_union] at eq
  unfold largeParts
  rw [eq, Finset.filter_insert]
  have missing : A ∉ (parts G (off S x A)).filter (fun B => 2 ≤ B.card) :=
    fun h => out (Finset.mem_filter.mp h).1
  split <;> simp [*, Finset.card_insert_of_notMem missing]

theorem bridge_first (ctx : BridgeCase G S x y A)
    (count : (largeParts G (S \ {x})).card ≠ 1) :
    alpha G (S \ {x}) ≤ 2 * f G S {x} := by
  obtain ⟨_, _, root, _⟩ := bridge_layout ctx
  obtain ⟨_, K, play, hole, ind, score⟩ :=
    rooted_batch ctx.bad.below ctx.bad.hx Finset.sdiff_subset root count
  have restore : insert x (S \ {x}) = S := by have := ctx.bad.hx; grind
  rw [restore] at play
  have eq : pegs (S \ {x}) K = pegs S K := by unfold pegs; grind
  rw [eq] at ind score
  exact earn_after_full (.refl play.wellFormed.1)
    ⟨K, play, ⟨Finset.sdiff_subset, ind.2⟩, score⟩

theorem bridge_second (ctx : BridgeCase G S x y A)
    (count : (largeParts G (off S x A)).card ≠ 1) :
    alpha G (off S x A) + 2 * f G A {y} ≤ 2 * f G S {x, y} ∧
    alpha G (S \ {x}) ≤ 2 * f G S {x, y} + 1 := by
  obtain ⟨board, sep, ra, rd⟩ := rooted_split ctx.bad.conn ctx.bad.hx ctx.part
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp ctx.part
  have valid : ({x, y} : Finset V) ⊆ S :=
    Finset.insert_subset ctx.bad.hx (Finset.singleton_subset_iff.mpr ctx.bad.hy)
  have earn := earn_opt conn (Finset.singleton_subset_iff.mpr ctx.mark)
    (.inl (Finset.singleton_nonempty y))
  have score := rooted_batch_finish ctx.bad.below rd count sep ra.1 earn (.refl valid)
    (by rw [← board]) (by rw [← board, Finset.inter_eq_left.mpr valid])
    (by rw [← board]; simp)
  refine ⟨by rwa [Nat.add_comm] at score, ?_⟩
  have localBound : alpha G A ≤ 2 * f G A {y} + 1 := by
    by_cases big : 2 ≤ A.card
    · have ih := below_piece ctx.bad.below conn (sub.trans Finset.sdiff_subset)
        ctx.bad.hx ra.1 big
      exact (ih.2.1.1 y ctx.mark).2
    · have bound : alpha G A ≤ A.card := alpha_le fun _ hi => Finset.card_le_card hi.1
      omega
  obtain ⟨_, _, _, _, _, _, eq, _⟩ := bridge_layout ctx
  omega

theorem bridge_compulsory (ctx : BridgeCase G S x y A) (comp : Compulsory G S x) :
    (∀ B ∈ parts G (S \ {x}), 2 ≤ B.card) ∧
    (∀ B ∈ parts G (S \ {x}), ∀ c ∈ B, G.Adj x c → Omissible G B c) ∧
    2 ≤ (largeParts G (S \ {x})).card := by
  have big := fun B (hb : B ∈ parts G (S \ {x})) =>
    compulsory_part_card_ge_two ctx.bad.conn comp hb
  refine ⟨big, fun _ hb _ hc e => compulsory_contact_omissible comp hb hc e, ?_⟩
  obtain ⟨_, _, _, _, _, ⟨u, hu⟩, _⟩ := bridge_layout ctx
  obtain ⟨B, hb, _⟩ := part_exists G hu
  have large : B ∈ largeParts G (off S x A) :=
    mem_largeParts.mpr ⟨hb, big B (bridge_unmarked ctx hb).1⟩
  have pos := Finset.card_pos.mpr ⟨B, large⟩
  rw [bridge_counts ctx, ite_eq_left (big A ctx.part)]
  omega

end FoolsSolitaire
