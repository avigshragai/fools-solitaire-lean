module

public import LeanPractice.FoolsSolitaire.Cycle.DropMarked
public import LeanPractice.FoolsSolitaire.Cycle.Exchange
public import LeanPractice.FoolsSolitaire.Cycle.DropSmall
public import LeanPractice.FoolsSolitaire.Cycle.DropLarge

/-! # Excluding triangles and squares through the marked vertices -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S : Finset V} {x y a b : V}

private theorem drop_spare (bad : BadP G S x y) (cy : Compulsory G S y)
    (ha : a ∈ S) (ax : G.Adj a x) (ay : G.Adj a y)
    (spare : ∃ v ∈ S \ {x, y}, G.Adj a v)
    (path : G.Adj x y ∨ ∃ b ∈ S, b ≠ a ∧ G.Adj x b ∧ G.Adj y b) : False := by
  have om := (Edge.omissible_or (G := G) ⟨ha, bad.hy, ay⟩).resolve_right
    ((compulsory_iff bad.hy).mp cy)
  obtain ⟨A, part, hx⟩ := part_exists G (show x ∈ S \ {a} by simp [bad.hx, ax.ne.symm])
  have closed := (mem_parts_iff.mp part).2.2
  have route : y ∈ A ∧ (G.Adj x y ∨ ∃ b ∈ A, G.Adj x b ∧ G.Adj y b) := by
    have hy : y ∈ S \ {a} := by simp [bad.hy, ay.ne.symm]
    rcases path with xy | ⟨b, hb, ba, xb, yb⟩
    · exact ⟨closed x hx y hy xy, .inl xy⟩
    · have hbA := closed x hx b (by simp [hb, ba]) xb
      exact ⟨closed b hbA y hy yb.symm, .inr ⟨b, hbA, xb, yb⟩⟩
  obtain ⟨hy, cycle⟩ := route
  rcases Nat.eq_zero_or_pos (largeParts G (off S a A)).card with zero | pos
  · obtain ⟨v, hv, av⟩ := spare
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact cycle_drop_small bad ha ax ay om part hx hy ⟨v, hv.1, av, hv.2⟩ cycle zero
  by_cases two : (largeParts G (off S a A)).card = 2
  · exact cycle_drop_two bad ha ax ay om part hx hy two
  · exact cycle_drop_grouped bad ha ax ay om part hx hy pos two

theorem cycle_triangle (bad : BadP G S x y) (ha : a ∈ S)
    (xa : G.Adj x a) (ay : G.Adj a y) (xy : G.Adj x y) : False := by
  by_cases om : Omissible G S y
  · exact cycle_drop_marked bad om ha xa ay.symm (.inl xy)
  have cy := (compulsory_iff bad.hy).mpr om
  exact drop_spare bad cy ha xa.symm ay
    (cycle_spare_triangle cy bad.hx bad.hy bad.ne ha xa.symm ay xy) (.inl xy)

theorem cycle_square (bad : BadP G S x y) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b)
    (xa : G.Adj x a) (ay : G.Adj a y) (yb : G.Adj y b) (bx : G.Adj b x) : False := by
  have viaB : ∃ r ∈ S, r ≠ a ∧ G.Adj x r ∧ G.Adj y r := ⟨b, hb, ab.symm, bx.symm, yb⟩
  by_cases om : Omissible G S y
  · exact cycle_drop_marked bad om ha xa ay.symm (.inr viaB)
  have cy := (compulsory_iff bad.hy).mpr om
  rcases cycle_spare_square cy bad.hx bad.hy bad.ne ha hb ab xa.symm ay bx yb.symm with
    spare | spare
  · exact drop_spare bad cy ha xa.symm ay spare (.inr viaB)
  · exact drop_spare bad cy hb bx yb.symm spare (.inr ⟨a, ha, ab, xa, ay.symm⟩)

end FoolsSolitaire
