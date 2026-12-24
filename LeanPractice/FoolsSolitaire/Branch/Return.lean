module

public import LeanPractice.FoolsSolitaire.Core.Terminal

/-! # Returns from a branch -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V]

/-- Starting with the exterior hole x, leave both x and the contact c vacant.
The play uses all ambient edges on the enlarged board. -/
def Return (G : SimpleGraph V) (B : Finset V) (x c : V) (k : ℕ) : Prop :=
  x ∉ B ∧ c ∈ B ∧ ∃ H, Reach G (insert x B) {x} H ∧ x ∈ H ∧ c ∈ H ∧
    Independent G B (pegs B H) ∧ k ≤ (pegs B H).card

variable {G : SimpleGraph V} {B : Finset V} {x c d : V} {k : ℕ}

theorem Return.mono (h : Return G B x c k) {j : ℕ} (le : j ≤ k) :
    Return G B x c j := by
  obtain ⟨hx, hc, H, play, vx, vc, ind, count⟩ := h
  exact ⟨hx, hc, H, play, vx, vc, ind, le.trans count⟩

/-- In a two-vertex branch any first jump consumes both branch pegs.
Even an extra edge from x to d cannot enable a return. -/
theorem no_return_pair (G : SimpleGraph V) (x c d : V) (k : ℕ) :
    ¬ Return G {c, d} x c k := by
  rintro ⟨out, _, H, play, vx, vc, finish⟩
  have states : H = {x} ∨ (x ∉ H ∧ ({c, d} : Finset V) ⊆ H) := by
    clear vx vc finish
    induction play with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      obtain ⟨p, q, r, legal, rfl⟩ := step
      obtain ⟨_, hp, hq, _, diff, pr, qr, _, _, np, nq, hr⟩ := legal
      rcases ih with rfl | ⟨_, sub⟩
      · have rx := Finset.mem_singleton.mp hr
        subst r
        refine Or.inr ⟨by simp [jump, pr.symm, qr.symm], ?_⟩
        intro v hv
        simp only [jump, Finset.mem_insert, Finset.mem_singleton] at hp hq hv ⊢
        grind
      · have px := (Finset.mem_insert.mp hp).resolve_right (fun h => np (sub h))
        have qx := (Finset.mem_insert.mp hq).resolve_right (fun h => nq (sub h))
        exact (diff (px.trans qx.symm)).elim
  rcases states with rfl | ⟨nx, _⟩
  · exact out (by rw [← Finset.mem_singleton.mp vc]; simp)
  · exact nx vx

/-- The path x-c-d admits no return even with a zero peg requirement. -/
theorem no_return_K2 (_hx : x ∉ ({c, d} : Finset V)) (_hcd : G.Adj c d)
    (_hxc : G.Adj x c) (_hxd : ¬ G.Adj x d) : ¬ Return G {c, d} x c 0 :=
  no_return_pair G x c d 0

end FoolsSolitaire
