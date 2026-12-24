module

public import LeanPractice.FoolsSolitaire.Bridges.Join
public import LeanPractice.FoolsSolitaire.Branch.Split
public import LeanPractice.FoolsSolitaire.Local.Letters

/-! # Edge budgets on large unmarked branches -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B : Finset V} {x y c : V}

theorem bridge_budget (ctx : BridgeCase G S x y A)
    (big : B ∈ largeParts G (off S x A)) :
    ∃ c t, EdgeBudget G S x B c t := by
  obtain ⟨hb, size⟩ := mem_largeParts.mp big
  obtain ⟨part, _, sub, _⟩ := bridge_unmarked ctx hb
  obtain ⟨_, _, _, root⟩ := rooted_split ctx.bad.conn ctx.bad.hx ctx.part
  obtain ⟨c, t, xc, edge⟩ := rooted_pair root hb size
  have conn := (mem_parts_iff.mp hb).1
  have ih := ctx.bad.below B sub.1 conn size (Finset.card_lt_card sub)
  by_cases comp : Compulsory G S x
  · have om := compulsory_contact_omissible comp part edge.1 xc
    have out : x ∉ B := fun h => root.1 ((mem_parts_iff.mp hb).2.1 h)
    rcases branchBound_apply ih.2.2.2.2 om out xc with
      ⟨_, ret, score⟩ | ⟨u, hu, cu, bonus⟩ |
      ⟨rest, _, _, r, hr, _, _, _, _, _, _, cr, _, strict⟩
    · exact (bridge_return ctx big edge.1 xc ret score).elim
    · exact ⟨c, u, xc, ⟨edge.1, hu, cu⟩, by omega, fun _ => bonus⟩
    · exact (bridge_occupied ctx big edge.1 xc comp rest hr cr strict).elim
  · exact ⟨c, t, xc, edge, (letters_edge conn ih.1 edge).1, fun h => (comp h).elim⟩

theorem bridge_budget_at (ctx : BridgeCase G S x y A)
    (big : B ∈ largeParts G (off S x A)) (hc : c ∈ B) (xc : G.Adj x c) :
    ∃ t, EdgeBudget G S x B c t := by
  obtain ⟨u, t, budget⟩ := bridge_budget ctx big
  obtain ⟨_, _, _, _, _, _, only, _⟩ := bridge_unmarked ctx (mem_largeParts.mp big).1
  have eq := (only u budget.2.1.1 budget.1).trans (only c hc xc).symm
  exact ⟨t, eq ▸ budget⟩

end FoolsSolitaire
