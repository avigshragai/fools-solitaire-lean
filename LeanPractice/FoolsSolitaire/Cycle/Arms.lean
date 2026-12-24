module

public import LeanPractice.FoolsSolitaire.Cycle.Setup

/-! # Choosing an omissible arm and opening through it -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y a b d w : V}

structure PickArm (G : SimpleGraph V) (S : Finset V) (x a b d w : V) (A : Finset V) : Prop where
  hx : x ∈ S
  ha : a ∈ S
  hb : b ∈ S
  bx : b ≠ x
  xa : G.Adj x a
  ab : G.Adj a b
  choice : (d = a ∧ w = b) ∨ (d = b ∧ w = a ∧ Compulsory G S a)
  omissible : Omissible G S d
  part : A ∈ parts G (S \ {d})
  xA : x ∈ A
  wA : w ∈ A
  contact : ∃ t ∈ A, G.Adj d t ∧ t ≠ w

structure Deferred (G : SimpleGraph V) (S : Finset V) (x y a b : V) (A : Finset V) : Prop where
  hx : x ∈ S
  ha : a ∈ S
  hb : b ∈ S
  hy : y ∈ S
  bx : b ≠ x
  yx : y ≠ x
  ya : y ≠ a
  xa : G.Adj x a
  ab : G.Adj a b
  byAdj : G.Adj b y
  comp : Compulsory G S a
  part : A ∈ parts G (S \ {b})
  xA : x ∈ A
  aA : a ∈ A
  yA : y ∈ A
  one : (largeParts G (off S b A)).card = 1
  contacts : ∀ t ∈ A, G.Adj b t → t = a ∨ t = y
  far : ¬ Near G S x y

namespace PickArm

variable (h : PickArm G S x a b d w A)
include h

theorem hd : d ∈ S := h.choice.elim (fun e => e.1.symm ▸ h.ha) (fun e => e.1.symm ▸ h.hb)

theorem hw : w ∈ S := (Finset.mem_sdiff.mp ((mem_parts_iff.mp h.part).2.1 h.wA)).1

theorem dx : d ≠ x := by
  rcases h.choice with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h.xa.symm.ne
  · exact h.bx

theorem wx : w ≠ x := by
  rcases h.choice with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
  · exact h.bx
  · exact h.xa.symm.ne

theorem dw : G.Adj d w := by
  rcases h.choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
  · exact h.ab
  · exact h.ab.symm

theorem prefer (oa : Omissible G S a) : d = a ∧ w = b :=
  h.choice.resolve_right fun e => (compulsory_iff h.ha).mp e.2.2 oa

theorem neighbor {r : V} (hr : r ∈ S) (rd : r ≠ d) (adj : G.Adj x r ∨ G.Adj w r) :
    r ∈ A := by
  have keep : r ∈ S \ {d} := by simp [hr, rd]
  have closed := (mem_parts_iff.mp h.part).2.2
  exact adj.elim (closed x h.xA r keep) (closed w h.wA r keep)

end PickArm

theorem pick_arm (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) (bx : b ≠ x)
    (xa : G.Adj x a) (ab : G.Adj a b)
    (left : ∃ A ∈ parts G (S \ {a}), x ∈ A ∧ b ∈ A ∧ ∃ t ∈ A, G.Adj a t ∧ t ≠ b)
    (right : ∃ A ∈ parts G (S \ {b}), x ∈ A ∧ a ∈ A ∧ ∃ t ∈ A, G.Adj b t ∧ t ≠ a) :
    ∃ d w A, PickArm G S x a b d w A := by
  by_cases oa : Omissible G S a
  · obtain ⟨A, part, xA, bA, contact⟩ := left
    exact ⟨a, b, A, hx, ha, hb, bx, xa, ab, .inl ⟨rfl, rfl⟩, oa, part, xA, bA, contact⟩
  obtain ⟨A, part, xA, aA, contact⟩ := right
  have edge : Edge G S a b := ⟨ha, hb, ab⟩
  exact ⟨b, a, A, hx, ha, hb, bx, xa, ab, .inr ⟨rfl, rfl, (compulsory_iff ha).mpr oa⟩,
    edge.omissible_or.resolve_left oa, part, xA, aA, contact⟩

theorem pick_open (h : PickArm G S x a b d w A) (hy : y ∈ S)
    (yx : y ≠ x) (ya : y ≠ a) (yb : y ≠ b) :
    Reach G S {x} {d,w} ∧ Reach G S {x,y} {d,w,y} := by
  have first : Legal G S {x} b a x :=
    ⟨Finset.singleton_subset_iff.mpr h.hx, h.hb, h.ha, h.hx, h.ab.symm.ne, h.bx,
      h.xa.symm.ne, h.ab.symm, h.xa.symm, by simp [h.bx], by simp [h.xa.symm.ne], by simp⟩
  have second : Legal G S {x,y} b a x :=
    ⟨Finset.insert_subset h.hx (Finset.singleton_subset_iff.mpr hy),
      h.hb, h.ha, h.hx, h.ab.symm.ne, h.bx, h.xa.symm.ne,
      h.ab.symm, h.xa.symm, by simp [h.bx, yb.symm], by simp [h.xa.symm.ne, ya.symm], by simp⟩
  have holes (H : Finset V) : insert b (insert a H) = insert d (insert w H) := by
    rcases h.choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
    · exact Finset.insert_comm _ _ _
    · rfl
  constructor
  · have play := first.step.reach
    rw [jump, holes] at play
    simpa using play
  · have play := second.step.reach
    rw [jump, holes] at play
    simpa [yx, yx.symm] using play

theorem pick_deletion (h : PickArm G S x a b d w A) (_hy : y ∈ S)
    (_yx : y ≠ x) (_ya : y ≠ a) (_yb : y ≠ b) (out : y ∉ A) :
    (∀ B ∈ parts G (S \ {d}), y ∈ B → Disjoint B A) ∧
    (∀ r ∈ S, r ≠ d → G.Adj x r ∨ G.Adj w r → r ∈ A) := by
  refine ⟨?_, fun _ hr rd adj => h.neighbor hr rd adj⟩
  intro B part yB
  exact (parts_separated G _ B part A h.part (fun e => out (e ▸ yB))).1

end FoolsSolitaire
