module

public import LeanPractice.FoolsSolitaire.Cycle.Direction
public import LeanPractice.FoolsSolitaire.Cycle.Six

/-! # Coverage by the main parts of two disjoint arms -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A E : Finset V} {x y a b d w z t e v : V}

private theorem intact_arm (h : PickArm G S x a b d w A)
    (j : PickArm G S x z t e v E) (dis : Disjoint ({a,b} : Finset V) {z,t}) :
    a ∈ E ∧ b ∈ E ∧ d ∈ E := by
  have he : e ∈ ({z,t} : Finset V) := by
    rcases j.choice with k | k <;> simp [k.1]
  have ae : a ≠ e := fun eq => Finset.disjoint_left.mp dis (by simp : a ∈ ({a,b} : Finset V))
    (eq.symm ▸ he)
  have be : b ≠ e := fun eq => Finset.disjoint_left.mp dis (by simp : b ∈ ({a,b} : Finset V))
    (eq.symm ▸ he)
  have ha := j.neighbor h.ha ae (.inl h.xa)
  have hb := (mem_parts_iff.mp j.part).2.2 a ha b (by simp [h.hb, be]) h.ab
  exact ⟨ha, hb, h.choice.elim (fun k => k.1.symm ▸ ha) (fun k => k.1.symm ▸ hb)⟩

private theorem avoid_arm (bad : BadP G S x y) (h : PickArm G S x a b d w A)
    (j : PickArm G S x z t e v E) (dis : Disjoint ({a,b} : Finset V) {z,t})
    (ha : a ∈ E) (hb : b ∈ E) : y ∉ ({a,b} : Finset V) := by
  intro hy
  have out := Finset.disjoint_left.mp dis hy
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out hy
  have yE : y ∈ E := hy.elim (fun eq => eq.symm ▸ ha) (fun eq => eq.symm ▸ hb)
  apply (direction_deferred bad j out.1 out.2 yE).1.far
  rcases hy with rfl | rfl
  · exact .inl h.xa
  · exact .inr ⟨a, h.ha, h.xa, h.ab⟩

private theorem touched_part {C : Finset V} {u : V}
    (j : PickArm G S x z t e v E) (part : C ∈ parts G (S \ {d,e}))
    (hu : u ∈ C) (hd : d ∈ E) (adj : G.Adj u d) : C ⊆ E := by
  obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp part
  have keep : C ⊆ S \ {e} := by grind
  have closed := (mem_parts_iff.mp j.part).2
  exact connected_subset_closed conn keep closed ⟨u, hu, closed.2 d hd u (keep hu) adj.symm⟩

theorem long_arms_impossible (bad : BadP G S x y) (h : PickArm G S x a b d w A)
    (j : PickArm G S x z t e v E) (dis : Disjoint ({a,b} : Finset V) {z,t}) : False := by
  obtain ⟨ha, hb, hd⟩ := intact_arm h j dis
  obtain ⟨hz, ht, he⟩ := intact_arm j h dis.symm
  have left := avoid_arm bad h j dis ha hb
  have right := avoid_arm bad j h dis.symm hz ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at left right
  have yd : y ≠ d := by rcases h.choice with k | k <;> grind
  have ye : y ≠ e := by rcases j.choice with k | k <;> grind
  have keep : y ∈ S \ {d,e} := by simp [bad.hy, yd, ye]
  obtain ⟨C, part, yc⟩ := part_exists G keep
  obtain ⟨u, hu, r, hr, adj⟩ := part_contact bad.conn
    (Finset.insert_subset h.hd (Finset.singleton_subset_iff.mpr j.hd)) (by simp) part
  have covered : y ∈ A ∨ y ∈ E := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact .inr (touched_part j part hu hd adj yc)
    · rw [Finset.pair_comm] at part
      exact .inl (touched_part h part hu he adj yc)
  have deferA := fun yA => (direction_deferred bad h left.1 left.2 yA).1
  have deferE := fun yE => (direction_deferred bad j right.1 right.2 yE).1
  rcases covered with yA | yE
  · have first := deferA yA
    have yE := (mem_parts_iff.mp j.part).2.2 b hb y (by simp [bad.hy, ye]) first.byAdj
    exact cycle_six bad first (deferE yE) dis
  · have second := deferE yE
    have yA := (mem_parts_iff.mp h.part).2.2 t ht y (by simp [bad.hy, yd]) second.byAdj
    exact cycle_six bad (deferA yA) second dis

end FoolsSolitaire
