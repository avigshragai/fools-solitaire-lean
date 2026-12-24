module

public import LeanPractice.FoolsSolitaire.Bridges.Baseline
public import LeanPractice.FoolsSolitaire.Branch.Join
public import LeanPractice.FoolsSolitaire.Graph.Cuts

/-! # Continuing on the complement of an unmarked branch -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B : Finset V} {x y c r : V}

theorem bridge_complement (ctx : BridgeCase G S x y A)
    (big : B ∈ largeParts G (off S x A)) (hc : c ∈ B) (xc : G.Adj x c) :
    let M := S \ B
    Connected G M ∧ x ∈ M ∧ y ∈ M ∧ 2 ≤ M.card ∧ M.card < S.card ∧
    alpha G S ≤ alpha G B + alpha G M ∧ Bundle G M ∧
    B ∪ M = S ∧ Disjoint B M ∧
    ∀ u ∈ B, ∀ v ∈ M, G.Adj u v → u = c ∧ v = x := by
  obtain ⟨part, ny, sub, z, _, _, only, cut⟩ :=
    bridge_unmarked ctx (mem_largeParts.mp big).1
  obtain ⟨_, _, left, right⟩ := rooted_split ctx.bad.conn ctx.bad.hx part
  have hx := ctx.bad.hx
  have nx := left.1
  have xm := Finset.mem_sdiff.mpr ⟨hx, nx⟩
  have ym := Finset.mem_sdiff.mpr ⟨ctx.bad.hy, ny⟩
  have conn : Connected G (S \ B) := by
    rw [show S \ B = insert x (off S x B) by unfold off; grind]
    exact right.2
  have size : 2 ≤ (S \ B).card := by
    have pair : ({x,y} : Finset V) ⊆ S \ B :=
      Finset.insert_subset xm (Finset.singleton_subset_iff.mpr ym)
    simpa [ctx.bad.ne] using Finset.card_le_card pair
  have cs := sub.1 hc
  have lt : (S \ B).card < S.card :=
    Finset.card_lt_card ⟨Finset.sdiff_subset, fun back => (Finset.mem_sdiff.mp (back cs)).2 hc⟩
  have board : B ∪ (S \ B) = S := by have := sub.1; grind
  have bound := alpha_union_upper G B (S \ B)
  rw [board] at bound
  rw [only c hc xc]
  exact ⟨conn, xm, ym, size, lt, bound, ctx.bad.below _ Finset.sdiff_subset conn size lt,
    board, Finset.disjoint_left.mpr fun _ h m => (Finset.mem_sdiff.mp m).2 h, cut⟩

theorem bridge_return (ctx : BridgeCase G S x y A)
    (big : B ∈ largeParts G (off S x A)) (hc : c ∈ B) (xc : G.Adj x c)
    {k : ℕ} (ret : Return G B x c k) (score : 2 * k ≥ alpha G B) : False := by
  obtain ⟨_, xm, ym, _, _, bound, ih, board, d, cut⟩ := bridge_complement ctx big hc xc
  obtain ⟨one, two⟩ := ret.join d xm ym ctx.bad.ne cut
  rw [board] at one two
  have pair := (ih.1 x xm y ym ctx.bad.ne).2.2.2
  exact ctx.bad.fail ⟨ctx.bad.hx, ctx.bad.hy, ctx.bad.ne, by omega⟩

private theorem occupied_play (nx : x ∉ B) (hc : c ∈ B) (xc : G.Adj x c)
    (conn : Connected G (B \ {c})) (hr : r ∈ B \ {c}) (cr : G.Adj c r) :
    ∃ H, Reach G (insert x B) {x} H ∧ x ∉ H ∧ c ∈ H ∧
      Independent G B (pegs B H) ∧ f G (B \ {c}) {r} ≤ (pegs B H).card := by
  have rb := (Finset.mem_sdiff.mp hr).1
  have step : Step G (insert x B) {x} {r,c} :=
    opening_step cr.symm xc.symm (by simp [rb]) (by simp [hc]) (by simp)
      (by grind) (by grind) (by simp) (by simp [jump])
  obtain ⟨K, play, ind, count⟩ := earn_opt conn (Finset.singleton_subset_iff.mpr hr)
    (.inl (Finset.singleton_nonempty r))
  have sub : K ⊆ B \ {c} := play.wellFormed.2
  have start : ({r,c} : Finset V) ∩ (B \ {c}) = {r} := by grind
  rw [← start] at play
  have full := step.reach.trans (play.lift
    (Finset.sdiff_subset.trans (Finset.subset_insert x B)) step.wellFormed.2)
  rw [show ({r,c} : Finset V) \ (B \ {c}) = {c} by grind] at full
  refine ⟨_, full, by grind, by simp, ?_⟩
  rw [show pegs B ({c} ∪ K) = pegs (B \ {c}) K by unfold pegs; grind]
  exact ⟨⟨Finset.sdiff_subset.trans Finset.sdiff_subset, ind.2⟩, by omega⟩

theorem bridge_occupied (ctx : BridgeCase G S x y A)
    (big : B ∈ largeParts G (off S x A)) (hc : c ∈ B) (xc : G.Adj x c)
    (comp : Compulsory G S x) (conn : Connected G (B \ {c}))
    (hr : r ∈ B \ {c}) (cr : G.Adj c r)
    (strict : 2 * f G (B \ {c}) {r} > alpha G B) : False := by
  obtain ⟨cm, xm, ym, _, _, bound, ih, board, d, cut⟩ := bridge_complement ctx big hc xc
  obtain ⟨_, play, ox, vc, ind, count⟩ :=
    occupied_play (Finset.mem_sdiff.mp xm).2 hc xc conn hr cr
  have joined := join_occupied_connected play ox vc ind count d xm ym ctx.bad.ne cm cut
  rw [board] at joined
  have rest := (ih.2.1.1 y ym).2
  have second : alpha G B + alpha G (S \ B) ≤ 2 * f G S {x,y} := by omega
  have many := (bridge_compulsory ctx comp).2.2
  have first := bridge_first ctx (by omega)
  have target := alpha_delete_compulsory comp
  exact ctx.bad.fail ⟨ctx.bad.hx, ctx.bad.hy, ctx.bad.ne, by omega⟩

end FoolsSolitaire
