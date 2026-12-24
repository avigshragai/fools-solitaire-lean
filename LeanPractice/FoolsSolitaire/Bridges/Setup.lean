module

public import LeanPractice.FoolsSolitaire.Cycle.Setup
public import LeanPractice.FoolsSolitaire.Openings.RootGroups
public import LeanPractice.FoolsSolitaire.Graph.Exchange

/-! # Contacts when every edge at the opening hole is a bridge -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B D : Finset V} {x y : V}

structure BridgeCase (G : SimpleGraph V) (S : Finset V) (x y : V) (A : Finset V) : Prop where
  bad : BadP G S x y
  pre : PrescribedBound G S
  nocycle : ¬ TwoAt G S x
  noleaf : ∀ s, ¬ LeafAt G S x s
  part : A ∈ parts G (S \ {x})
  mark : y ∈ A

def EdgeBudget (G : SimpleGraph V) (S : Finset V) (x : V) (B : Finset V) (c t : V) : Prop :=
  G.Adj x c ∧ Edge G B c t ∧ alpha G B ≤ f G B {c} + f G B {t} ∧
    (Compulsory G S x → alpha G B + 1 ≤ f G B {c} + f G B {t})

theorem below_restrict (ih : Below G S) (sub : D ⊆ S) : Below G D :=
  fun T ht conn size lt =>
    ih T (ht.trans sub) conn size (lt_of_lt_of_le lt (Finset.card_le_card sub))

theorem alpha_union_upper (G : SimpleGraph V) (A B : Finset V) :
    alpha G (A ∪ B) ≤ alpha G A + alpha G B := by
  apply alpha_le
  intro I hi
  have sub := hi.1
  have cover : I = (I ∩ A) ∪ (I ∩ B) := by grind
  calc
    I.card = ((I ∩ A) ∪ (I ∩ B)).card := congrArg Finset.card cover
    _ ≤ (I ∩ A).card + (I ∩ B).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (hi.restrict A).card_le_alpha (hi.restrict B).card_le_alpha

theorem part_unique_contact (conn : Connected G S) (hx : x ∈ S) (no : ¬ TwoAt G S x)
    (ha : A ∈ parts G (S \ {x})) :
    ∃ z ∈ A, G.Adj x z ∧ ∀ u ∈ A, G.Adj x u → u = z := by
  obtain ⟨z, hz, v, hv, e⟩ := part_contact conn (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x) ha
  obtain rfl := Finset.mem_singleton.mp hv
  refine ⟨z, hz, e.symm, ?_⟩
  intro u hu xu
  by_contra ne
  exact no ⟨A, ha, u, hu, z, hz, ne, xu, e.symm⟩

theorem bridge_layout (ctx : BridgeCase G S x y A) :
    S \ {x} = A ∪ off S x A ∧ Apart G A (off S x A) ∧
    RootedAt G x (S \ {x}) ∧ RootedAt G x A ∧ RootedAt G x (off S x A) ∧
    (off S x A).Nonempty ∧ alpha G (S \ {x}) = alpha G A + alpha G (off S x A) ∧
    ∃ z ∈ A, G.Adj x z ∧ ∀ u ∈ A, G.Adj x u → u = z := by
  obtain ⟨sub, split, sep⟩ := part_split ctx.part
  obtain ⟨restore, _, left, right⟩ := rooted_split ctx.bad.conn ctx.bad.hx ctx.part
  obtain ⟨z, hz, xz, only⟩ := part_unique_contact ctx.bad.conn ctx.bad.hx ctx.nocycle ctx.part
  refine ⟨split, sep, ⟨by simp, ?_⟩, left, right, ?_, ?_, z, hz, xz, only⟩
  · unfold off at restore
    rw [split, ← restore]
    exact ctx.bad.conn
  · by_contra empty
    apply ctx.noleaf z
    refine ⟨⟨ctx.bad.hx, (Finset.mem_sdiff.mp (sub hz)).1, xz⟩, ?_⟩
    intro u hu xu
    apply only u _ xu
    by_contra out
    exact empty ⟨u, Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hu, fun h => xu.symm.ne (Finset.mem_singleton.mp h)⟩, out⟩⟩
  · exact (congrArg (alpha G) split).trans (alpha_apart sep)

theorem bridge_unmarked (ctx : BridgeCase G S x y A) (hb : B ∈ parts G (off S x A)) :
    B ∈ parts G (S \ {x}) ∧ y ∉ B ∧ B ⊂ S ∧
    ∃ c ∈ B, G.Adj x c ∧ (∀ u ∈ B, G.Adj x u → u = c) ∧
      ∀ u ∈ B, ∀ v ∈ S \ B, G.Adj u v → u = c ∧ v = x := by
  obtain ⟨split, sep, _⟩ := bridge_layout ctx
  have part : B ∈ parts G (S \ {x}) := by
    rw [split, parts_apart sep]
    exact Finset.mem_union_right _ hb
  have out : y ∉ B := fun h =>
    (Finset.mem_sdiff.mp ((mem_parts_iff.mp hb).2.1 h)).2 ctx.mark
  obtain ⟨_, sub, closed⟩ := mem_parts_iff.mp part
  obtain ⟨c, hc, xc, only⟩ := part_unique_contact ctx.bad.conn ctx.bad.hx ctx.nocycle part
  refine ⟨part, out, ⟨sub.trans Finset.sdiff_subset, fun back => out (back ctx.bad.hy)⟩,
    c, hc, xc, only, ?_⟩
  intro u hu v hv e
  obtain ⟨vs, vb⟩ := Finset.mem_sdiff.mp hv
  have vx : v = x := by
    by_contra ne
    exact vb (closed u hu v (Finset.mem_sdiff.mpr ⟨vs, by simp [ne]⟩) e)
  subst v
  exact ⟨only u hu e.symm, rfl⟩

end FoolsSolitaire
