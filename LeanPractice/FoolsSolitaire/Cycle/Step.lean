module

public import LeanPractice.FoolsSolitaire.Cycle.ShortCoverage
public import LeanPractice.FoolsSolitaire.Cycle.LongCoverage

/-! # The paired bound when the first hole lies on a cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private theorem pick_cycle_arm {S T : Finset V} {x a b z t : V}
    (hx : x ∈ S) (ha : a ∈ S) (hz : z ∈ S) (az : a ≠ z)
    (xa : G.Adj x a) (ab : G.Adj a b) (xz : G.Adj x z) (zt : G.Adj z t)
    (ct : Connected G T) (keep : T ⊆ S \ {a}) (hb : b ∈ T) (ht : t ∈ T)
    (bx : b ≠ x) (bz : b ≠ z) (bt : b ≠ t) :
    ∃ d w A, PickArm G S x a b d w A := by
  refine pick_arm hx ha (Finset.mem_sdiff.mp (keep hb)).1 bx xa ab ?_ ?_
  · obtain ⟨A, part, xA⟩ := part_exists G (show x ∈ S \ {a} by simp [hx, xa.ne])
    have closed := (mem_parts_iff.mp part).2
    have zA := closed.2 x xA z (by simp [hz, az.symm]) xz
    have tA := closed.2 z zA t (keep ht) zt
    exact ⟨A, part, xA, connected_subset_closed ct keep closed ⟨t, ht, tA⟩ hb,
      x, xA, xa.symm, bx.symm⟩
  · obtain ⟨A, part, xA⟩ := part_exists G (show x ∈ S \ {b} by simp [hx, bx.symm])
    have closed := (mem_parts_iff.mp part).2
    have zA := closed.2 x xA z (by simp [hz, bz.symm]) xz
    refine ⟨A, part, xA, closed.2 x xA a (by simp [ha, ab.ne]) xa, ?_⟩
    -- Follow the component on the t side back to a contact of b distinct from a.
    obtain ⟨U, hU, tU⟩ := part_exists G (show t ∈ T \ {b} by simp [ht, bt.symm])
    obtain ⟨cu, su, _⟩ := mem_parts_iff.mp hU
    have sub : U ⊆ S \ {b} := by
      intro u hu
      obtain ⟨ut, ub⟩ := Finset.mem_sdiff.mp (su hu)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (keep ut)).1, ub⟩
    have tA := closed.2 z zA t (sub tU) zt
    obtain ⟨u, hu, v, hv, uv⟩ := part_contact ct (Finset.singleton_subset_iff.mpr hb)
      (Finset.singleton_nonempty b) hU
    have ua : u ≠ a := by
      simpa using (Finset.mem_sdiff.mp (keep (Finset.mem_sdiff.mp (su hu)).1)).2
    exact ⟨u, connected_subset_closed cu sub closed ⟨t, tU, tA⟩ hu,
      Finset.mem_singleton.mp hv ▸ uv.symm, ua⟩

theorem cycle_step (S : Finset V) (conn : Connected G S) (_size : 2 ≤ S.card)
    (ih : Below G S) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S)
    (ne : x ≠ y) (cyc : TwoAt G S x) : P G S x y := by
  by_contra fail
  have bad : BadP G S x y := ⟨conn, ih, hx, hy, ne, fail⟩
  obtain ⟨C, hC, a, ha, z, hz, az, xa, xz⟩ := cyc
  obtain ⟨cc, sub, _⟩ := mem_parts_iff.mp hC
  have sa := (Finset.mem_sdiff.mp (sub ha)).1
  have sz := (Finset.mem_sdiff.mp (sub hz)).1
  by_cases adj : G.Adj a z
  · exact short_triangle bad sa sz xa adj xz.symm
  obtain ⟨T, hT, ⟨b, hb, ab⟩, t, ht, zt⟩ := common_part_of_nonadjacent cc ha hz az adj
  obtain ⟨ct, st, _⟩ := mem_parts_iff.mp hT
  have inside {u : V} (hu : u ∈ T) : u ∈ S ∧ u ≠ x ∧ u ≠ a ∧ u ≠ z := by
    obtain ⟨uc, avoid⟩ := Finset.mem_sdiff.mp (st hu)
    obtain ⟨us, ux⟩ := Finset.mem_sdiff.mp (sub uc)
    exact ⟨us, by simpa using ux, by simpa using avoid⟩
  obtain ⟨sb, bx, _, bz⟩ := inside hb
  by_cases bt : b = t
  · subst t
    exact short_square bad sa sb sz bx az xa ab zt.symm xz.symm
  obtain ⟨_, tx, ta, _⟩ := inside ht
  have keepA : T ⊆ S \ {a} := fun _ hu => by simp [(inside hu).1, (inside hu).2.2.1]
  have keepZ : T ⊆ S \ {z} := fun _ hu => by simp [(inside hu).1, (inside hu).2.2.2]
  obtain ⟨d, w, A, left⟩ := pick_cycle_arm hx sa sz az xa ab xz zt ct keepA hb ht bx bz bt
  obtain ⟨e, v, E, right⟩ :=
    pick_cycle_arm hx sz sa az.symm xz zt xa ab ct keepZ ht hb tx ta (Ne.symm bt)
  apply long_arms_impossible bad left right
  simp [Finset.disjoint_left, az, ta.symm, bz, bt]

end FoolsSolitaire
