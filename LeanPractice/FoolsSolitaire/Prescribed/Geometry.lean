module

public import LeanPractice.FoolsSolitaire.Graph.Rooted

/-! # Deleting an omissible neighbor along a cycle through the opening hole -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x : V}

def TwoAt (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ∃ C ∈ parts G (S \ {x}), ∃ a ∈ C, ∃ z ∈ C, a ≠ z ∧ G.Adj x a ∧ G.Adj x z

private theorem survives {u d : V} (hu : u ∈ S) (hne : u ≠ d) : u ∈ S \ {d} :=
  Finset.mem_sdiff.mpr ⟨hu, fun h => hne (Finset.mem_singleton.mp h)⟩

private theorem triangle_side {d w : V} (hx : x ∈ S) (hw : w ∈ S)
    (xd : G.Adj x d) (xw : G.Adj x w) (dw : G.Adj d w) :
    ∃ A ∈ parts G (S \ {d}), x ∈ A ∧ w ∈ A ∧ ∃ t ∈ A, G.Adj d t ∧ t ≠ w := by
  obtain ⟨A, hA, xa⟩ := part_exists G (survives hx xd.ne)
  exact ⟨A, hA, xa, (mem_parts_iff.mp hA).2.2 x xa w (survives hw dw.symm.ne) xw,
    x, xa, xd.symm, xw.ne⟩

theorem two_contact_arm (hx : x ∈ S) (h : TwoAt G S x) :
    ∃ a ∈ S \ {x}, ∃ b ∈ S \ {x}, G.Adj x a ∧ G.Adj a b ∧
      (∃ A ∈ parts G (S \ {a}), x ∈ A ∧ b ∈ A ∧ ∃ t ∈ A, G.Adj a t ∧ t ≠ b) ∧
      (∃ A ∈ parts G (S \ {b}), x ∈ A ∧ a ∈ A ∧ ∃ t ∈ A, G.Adj b t ∧ t ≠ a) := by
  obtain ⟨C, hC, a, ha, z, hz, az, xa, xz⟩ := h
  obtain ⟨cc, sub, _⟩ := mem_parts_iff.mp hC
  have sa := (Finset.mem_sdiff.mp (sub ha)).1
  have sz := (Finset.mem_sdiff.mp (sub hz)).1
  by_cases e : G.Adj a z
  · exact ⟨a, sub ha, z, sub hz, xa, e, triangle_side hx sz xa xz e,
      triangle_side hx sa xz xa e.symm⟩
  obtain ⟨T, hT, ⟨b, hb, ab⟩, l, hl, zl⟩ := common_part_of_nonadjacent cc ha hz az e
  obtain ⟨ct, st, _⟩ := mem_parts_iff.mp hT
  have inC {u : V} (hu : u ∈ T) := (Finset.mem_sdiff.mp (st hu)).1
  have inS {u : V} (hu : u ∈ T) := (Finset.mem_sdiff.mp (sub (inC hu))).1
  have avoid {u : V} (hu : u ∈ T) : u ≠ a ∧ u ≠ z := by
    simpa using (Finset.mem_sdiff.mp (st hu)).2
  have bx : b ≠ x := by simpa using (Finset.mem_sdiff.mp (sub (inC hb))).2
  refine ⟨a, sub ha, b, sub (inC hb), xa, ab, ?_, ?_⟩
  · obtain ⟨A, hA, xA⟩ := part_exists G (survives hx xa.ne)
    have closed := (mem_parts_iff.mp hA).2
    have zA := closed.2 x xA z (survives sz az.symm) xz
    have keep : T ⊆ S \ {a} := fun _ hu => survives (inS hu) (avoid hu).1
    have lA := closed.2 z zA l (keep hl) zl
    exact ⟨A, hA, xA, connected_subset_closed ct keep closed ⟨l, hl, lA⟩ hb,
      x, xA, xa.symm, bx.symm⟩
  · obtain ⟨A, hA, xA⟩ := part_exists G (survives hx bx.symm)
    have closed := (mem_parts_iff.mp hA).2
    have zA := closed.2 x xA z (survives sz (avoid hb).2.symm) xz
    refine ⟨A, hA, xA, closed.2 x xA a (survives sa ab.ne) xa, ?_⟩
    by_cases lb : l = b
    · subst l
      exact ⟨z, zA, zl.symm, az.symm⟩
    obtain ⟨U, hU, lU⟩ := part_exists G (survives hl lb)
    obtain ⟨cu, su, _⟩ := mem_parts_iff.mp hU
    have keep : U ⊆ S \ {b} := by
      intro u hu
      obtain ⟨ut, ub⟩ := Finset.mem_sdiff.mp (su hu)
      exact Finset.mem_sdiff.mpr ⟨inS ut, ub⟩
    have lA := closed.2 z zA l (keep lU) zl
    obtain ⟨t, ht, v, hv, tv⟩ := part_contact ct (Finset.singleton_subset_iff.mpr hb)
      (Finset.singleton_nonempty b) hU
    exact ⟨t, connected_subset_closed cu keep closed ⟨l, lU, lA⟩ ht,
      Finset.mem_singleton.mp hv ▸ tv.symm, (avoid (Finset.mem_sdiff.mp (su ht)).1).1⟩

theorem cycle_deletion (hx : x ∈ S) (h : TwoAt G S x) :
    ∃ d w, Omissible G S d ∧ Edge G S d w ∧ x ≠ w ∧ Reach G S {x} {d,w} ∧
      ∃ A ∈ parts G (S \ {d}), x ∈ A ∧ w ∈ A ∧ ∃ t ∈ A, G.Adj d t ∧ t ≠ w := by
  obtain ⟨a, ha, b, hb, xa, ab, left, right⟩ := two_contact_arm hx h
  obtain ⟨sa, ax⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨sb, bx⟩ := Finset.mem_sdiff.mp hb
  have ne : b ≠ x := by simpa using bx
  have legal : Legal G S {x} b a x :=
    ⟨Finset.singleton_subset_iff.mpr hx, sb, sa, hx, ab.symm.ne, ne, xa.symm.ne,
      ab.symm, xa.symm, bx, ax, Finset.mem_singleton_self _⟩
  have play : Reach G S {x} {b,a} := by simpa [jump] using legal.step.reach
  have edge : Edge G S a b := ⟨sa, sb, ab⟩
  rcases edge.omissible_or with oa | ob
  · have swap : ({a,b} : Finset V) = {b,a} := by ext u; simp [or_comm]
    exact ⟨a, b, oa, edge, ne.symm, by rwa [swap], left⟩
  · exact ⟨b, a, ob, ⟨sb, sa, ab.symm⟩, xa.ne, play, right⟩

end FoolsSolitaire
