module

public import LeanPractice.FoolsSolitaire.Endgame.TwoSides
public import LeanPractice.FoolsSolitaire.Endgame.Marked
public import LeanPractice.FoolsSolitaire.Endgame.ExitSingleton
public import LeanPractice.FoolsSolitaire.Endgame.ExitCycle

/-! # The final exits at the marked leaf and the bridge case -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S B D : Finset V} {x y c : V}

omit [DecidableEq V] in
private theorem sole_large_part (one : (largeParts G D).card = 1)
    (none : ¬ ∃ r, {r} ∈ parts G D) : D ∈ parts G D := by
  classical
  obtain ⟨A, eq⟩ := Finset.card_eq_one.mp one
  have part : A ∈ parts G D :=
    (mem_largeParts.mp (show A ∈ largeParts G D by simp [eq])).1
  have all : D ⊆ A := by
    intro v hv
    obtain ⟨C, pc, vc⟩ := part_exists G hv
    have size : 2 ≤ C.card := by
      have pos := Finset.card_pos.mpr (show C.Nonempty from ⟨v, vc⟩)
      by_contra small
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
      exact none ⟨r, pc⟩
    have big := mem_largeParts.mpr ⟨pc, size⟩
    rw [eq, Finset.mem_singleton] at big
    exact big ▸ vc
  have same := Finset.Subset.antisymm all (mem_parts_iff.mp part).2.1
  rwa [← same] at part

theorem marked_impossible (h : TwoSides G S x y {y} B c) : False := by
  obtain ⟨u, hu, cu, _, conn, size, count, om, low, noleaf, one, _⟩ := marked_core h
  by_cases single : ∃ r, {r} ∈ parts G ((B \ {c}) \ {u})
  · exact marked_exit_singleton h hu cu.symm count conn om one single
  have part := sole_large_part one single
  apply marked_exit_cycle h hu cu.symm count conn low
  obtain ⟨a, ha, ua⟩ := connected_neighbor conn size hu
  have contact {v : V} (hv : v ∈ B \ {c}) (uv : G.Adj u v) :
      v ∈ (B \ {c}) \ {u} :=
    Finset.mem_sdiff.mpr ⟨hv, fun e => uv.ne (Finset.mem_singleton.mp e).symm⟩
  by_contra noTwo
  refine noleaf a ⟨⟨hu, ha, ua⟩, ?_⟩
  intro v hv uv
  by_contra ne
  exact noTwo ⟨_, part, v, contact hv uv, a, contact ha ua, ne, uv, ua⟩

theorem bridge_step (S : Finset V) (conn : Connected G S) (_size : 2 ≤ S.card)
    (ih : Below G S) (pre : PrescribedBound G S) (x : V) (hx : x ∈ S)
    (y : V) (hy : y ∈ S) (ne : x ≠ y) (nocycle : ¬ TwoAt G S x)
    (noleaf : ∀ s, ¬ LeafAt G S x s) : P G S x y := by
  by_contra fail
  have hy' : y ∈ S \ {x} :=
    Finset.mem_sdiff.mpr ⟨hy, fun e => ne (Finset.mem_singleton.mp e).symm⟩
  obtain ⟨A, part, mark⟩ := part_exists G hy'
  have ctx : BridgeCase G S x y A :=
    ⟨⟨conn, ih, hx, hy, ne, fail⟩, pre, nocycle, noleaf, part, mark⟩
  obtain ⟨B, c, sides⟩ := bridge_two_sides ctx
  rw [two_sides_small sides] at sides
  exact marked_impossible sides

end FoolsSolitaire
