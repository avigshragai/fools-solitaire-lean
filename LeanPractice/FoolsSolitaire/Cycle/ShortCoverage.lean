module

public import LeanPractice.FoolsSolitaire.Cycle.Short
public import LeanPractice.FoolsSolitaire.Cycle.Direction
public import LeanPractice.FoolsSolitaire.Cycle.Separated

/-! # Triangles and squares through the first hole -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y a b z d w : V}

theorem short_arm_impossible (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
    (ya : y ≠ a) (yb : y ≠ b)
    (contact : ∃ t ∈ A, G.Adj d t ∧ t ≠ w ∧ Near G A w t ∧
      (t = x ∨ G.Adj x t ∨ Near G S x y)) : False := by
  obtain ⟨t, ht, dt, tw, near, close⟩ := contact
  by_cases hy : y ∈ A
  · obtain ⟨defer, rfl, rfl⟩ := direction_deferred bad arm ya yb hy
    have ty := (defer.contacts t ht dt).resolve_left tw
    subst t
    rcases close with yx | xy | h
    · exact bad.ne yx.symm
    · exact defer.far (.inl xy)
    · exact defer.far h
  · exact cycle_separated bad arm ya yb hy ⟨t, ht, dt, tw, near⟩

theorem short_triangle (bad : BadP G S x y) (ha : a ∈ S) (hz : z ∈ S)
    (xa : G.Adj x a) (az : G.Adj a z) (zx : G.Adj z x) : False := by
  by_cases ya : y = a
  · subst y
    exact cycle_triangle bad hz zx.symm az.symm xa
  by_cases yz : y = z
  · subst y
    exact cycle_triangle bad ha xa az zx.symm
  obtain ⟨d, w, A, arm⟩ := pick_arm bad.hx ha hz zx.ne xa az (by
    obtain ⟨A, part, hx⟩ := part_exists G (show x ∈ S \ {a} by simp [bad.hx, xa.ne])
    have hzA := (mem_parts_iff.mp part).2.2 x hx z (by simp [hz, az.symm.ne]) zx.symm
    exact ⟨A, part, hx, hzA, x, hx, xa.symm, zx.symm.ne⟩) (by
    obtain ⟨A, part, hx⟩ := part_exists G (show x ∈ S \ {z} by simp [bad.hx, zx.symm.ne])
    have haA := (mem_parts_iff.mp part).2.2 x hx a (by simp [ha, az.ne]) xa
    exact ⟨A, part, hx, haA, x, hx, zx, xa.ne⟩)
  apply short_arm_impossible bad arm ya yz
  rcases arm.choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
  · exact ⟨x, arm.xA, xa.symm, zx.symm.ne, .inl zx, .inl rfl⟩
  · exact ⟨x, arm.xA, zx, xa.ne, .inl xa.symm, .inl rfl⟩

private theorem square_avoiding (bad : BadP G S x y) (ha : a ∈ S) (hb : b ∈ S)
    (hz : z ∈ S) (bx : b ≠ x) (az : a ≠ z)
    (xa : G.Adj x a) (ab : G.Adj a b) (bz : G.Adj b z) (zx : G.Adj z x)
    (ya : y ≠ a) (yb : y ≠ b) : False := by
  obtain ⟨d, w, A, arm⟩ := pick_arm bad.hx ha hb bx xa ab (by
    obtain ⟨A, part, hx⟩ := part_exists G (show x ∈ S \ {a} by simp [bad.hx, xa.ne])
    have closed := (mem_parts_iff.mp part).2.2
    have hzA := closed x hx z (by simp [hz, az.symm]) zx.symm
    have hbA := closed z hzA b (by simp [hb, ab.symm.ne]) bz.symm
    exact ⟨A, part, hx, hbA, x, hx, xa.symm, bx.symm⟩) (by
    obtain ⟨A, part, hx⟩ := part_exists G (show x ∈ S \ {b} by simp [bad.hx, bx.symm])
    have closed := (mem_parts_iff.mp part).2.2
    have haA := closed x hx a (by simp [ha, ab.ne]) xa
    have hzA := closed x hx z (by simp [hz, bz.symm.ne]) zx.symm
    exact ⟨A, part, hx, haA, z, hzA, bz, az.symm⟩)
  apply short_arm_impossible bad arm ya yb
  rcases arm.choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
  · have hzA := arm.neighbor hz az.symm (.inl zx.symm)
    exact ⟨x, arm.xA, xa.symm, bx.symm, .inr ⟨z, hzA, bz, zx⟩, .inl rfl⟩
  · have hzA := arm.neighbor hz bz.symm.ne (.inl zx.symm)
    exact ⟨z, hzA, bz, az.symm, .inr ⟨x, arm.xA, xa.symm, zx.symm⟩, .inr (.inl zx.symm)⟩

theorem short_square (bad : BadP G S x y) (ha : a ∈ S) (hb : b ∈ S)
    (hz : z ∈ S) (bx : b ≠ x) (az : a ≠ z)
    (xa : G.Adj x a) (ab : G.Adj a b) (bz : G.Adj b z) (zx : G.Adj z x) : False := by
  by_cases yb : y = b
  · subst y
    exact cycle_square bad ha hz az xa ab bz zx
  by_cases ya : y = a
  · exact square_avoiding bad hz hb ha bx az.symm zx.symm bz.symm ab.symm xa.symm
      (ya ▸ az) yb
  · exact square_avoiding bad ha hb hz bx az xa ab bz zx ya yb

end FoolsSolitaire
