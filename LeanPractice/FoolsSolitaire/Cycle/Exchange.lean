module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Spare neighbors forced by independent set exchanges -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S I : Finset V} {x y a b : V}

private theorem add_common (hi : Independent G S I) (ha : a ∈ S)
    (away : ∀ v ∈ I, v ∈ S \ {x, y})
    (none : ¬ ∃ v ∈ S \ {x, y}, G.Adj a v) :
    Independent G S (insert a I) := by
  refine ⟨Finset.insert_subset ha hi.1, ?_⟩
  intro u hu' v hv'
  rcases Finset.mem_insert.mp hu' with rfl | hu <;>
    rcases Finset.mem_insert.mp hv' with rfl | hv
  · simp
  · exact fun e => none ⟨_, away _ hv, e⟩
  · exact fun e => none ⟨_, away _ hu, e.symm⟩
  · exact hi.2 _ hu _ hv

theorem cycle_spare_triangle (cy : Compulsory G S y) (_hx : x ∈ S) (_hy : y ∈ S)
    (_ne : x ≠ y) (ha : a ∈ S) (_ax : G.Adj a x) (ay : G.Adj a y) (xy : G.Adj x y) :
    ∃ v ∈ S \ {x, y}, G.Adj a v := by
  by_contra none
  obtain ⟨I, hi⟩ := alpha_attained G S
  have yi := cy.2 I hi
  have xi : x ∉ I := fun h => hi.1.2 x h y yi xy
  have ai : a ∉ I := fun h => hi.1.2 a h y yi ay
  have rest : Independent G S (I.erase y) :=
    ⟨(Finset.erase_subset _ _).trans hi.1.1, fun _ hu _ hv =>
      hi.1.2 _ (Finset.mem_of_mem_erase hu) _ (Finset.mem_of_mem_erase hv)⟩
  have enlarged := add_common rest ha (by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨rest.1 hv, by grind⟩) none
  have size : (insert a (I.erase y)).card = alpha G S := by
    rw [Finset.card_insert_of_notMem (by simp [ai]), Finset.card_erase_add_one yi, hi.2]
  have mem := cy.2 _ ⟨enlarged, size⟩
  simp [ay.ne.symm] at mem

theorem cycle_spare_square (cy : Compulsory G S y) (_hx : x ∈ S) (_hy : y ∈ S)
    (_ne : x ≠ y) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b)
    (ax : G.Adj a x) (ay : G.Adj a y) (_bx : G.Adj b x) (by' : G.Adj b y) :
    (∃ v ∈ S \ {x, y}, G.Adj a v) ∨ (∃ v ∈ S \ {x, y}, G.Adj b v) := by
  by_contra! none
  obtain ⟨I, hi⟩ := alpha_attained G S
  have yi := cy.2 I hi
  have ai : a ∉ I := fun h => hi.1.2 a h y yi ay
  have bi : b ∉ I := fun h => hi.1.2 b h y yi by'
  let J := (I.erase y).erase x
  have sub : J ⊆ I := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have rest : Independent G S J :=
    ⟨sub.trans hi.1.1, fun _ hu _ hv => hi.1.2 _ (sub hu) _ (sub hv)⟩
  have away : ∀ v ∈ J, v ∈ S \ {x, y} := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨rest.1 hv, by simp [J] at hv; grind⟩
  have first := add_common rest ha away (fun ⟨v, hv, e⟩ => none.1 v hv e)
  have enlarged := add_common first hb (x := x) (y := y) (by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · simp [ha, ax.ne, ay.ne]
    · exact away v h) (fun ⟨v, hv, e⟩ => none.2 v hv e)
  have bound : alpha G S ≤ (insert b (insert a J)).card := by
    have aj : a ∉ J := fun h => ai (sub h)
    have bj : b ∉ J := fun h => bi (sub h)
    rw [Finset.card_insert_of_notMem (by simp [ab.symm, bj]),
      Finset.card_insert_of_notMem aj, ← hi.2, ← Finset.card_erase_add_one yi]
    have loss : (I.erase y).card - 1 ≤ J.card := Finset.card_sub_one_le_card_erase
    omega
  have mem := cy.2 _ ⟨enlarged, le_antisymm enlarged.card_le_alpha bound⟩
  simp [J, ay.ne.symm, by'.ne.symm] at mem

end FoolsSolitaire
