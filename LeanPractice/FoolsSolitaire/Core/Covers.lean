module

public import LeanPractice.FoolsSolitaire.Core.Earn
public import LeanPractice.FoolsSolitaire.Openings.RootGroups
public import LeanPractice.FoolsSolitaire.Local.Letters

/-! # Independent finishes covering a board across two games -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A D H J I II K L : Finset V} {p x y : V}

def Covers (G : SimpleGraph V) (D H J : Finset V) : Prop :=
  ∃ m n, Earn G D H m ∧ Earn G D J n ∧ 2 * alpha G D ≤ m + n

theorem covers_swap (c : Covers G D H J) : Covers G D J H := by
  obtain ⟨m, n, a, b, bound⟩ := c
  exact ⟨n, m, b, a, by rwa [Nat.add_comm]⟩

theorem covers_apart (a : Covers G A H J) (b : Covers G D K L) (sep : Apart G A D) :
    Covers G (A ∪ D) (H ∪ K) (J ∪ L) := by
  obtain ⟨_, _, ah, aj, left⟩ := a
  obtain ⟨_, _, dk, dl, right⟩ := b
  refine ⟨_, _, earn_apart ah dk sep, earn_apart aj dl sep, ?_⟩
  rw [alpha_apart sep]
  omega

theorem covers_opt (conn : Connected G D) (vh : WellFormed D H) (vj : WellFormed D J)
    (nh : H.Nonempty) (nj : J.Nonempty) (bound : alpha G D ≤ f G D H + f G D J) :
    Covers G D H J :=
  ⟨_, _, earn_opt conn vh (.inl nh), earn_opt conn vj (.inl nj), by omega⟩

theorem covers_pair (conn : Connected G D) (pair : P G D x y) :
    Covers G D {x} {x, y} := by
  obtain ⟨hx, hy, _, bound⟩ := pair
  exact covers_opt conn (Finset.singleton_subset_iff.mpr hx)
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (by simp) (by simp) bound

theorem covers_fixed (vh : WellFormed D H) (vj : WellFormed D J)
    (ih : Independent G D (pegs D H)) (ij : Independent G D (pegs D J))
    (bound : alpha G D ≤ (pegs D H).card + (pegs D J).card) :
    Covers G D H J :=
  ⟨_, _, earn_fixed vh ih, earn_fixed vj ij, by omega⟩

theorem covers_after (first : Reach G S I K) (second : Reach G S II L) (sub : D ⊆ S)
    (startH : K ∩ D = H) (startJ : L ∩ D = J)
    (vacK : S \ D ⊆ K) (vacL : S \ D ⊆ L) (c : Covers G D H J) :
    alpha G D ≤ f G S I + f G S II := by
  obtain ⟨_, _, a, b, bound⟩ := c
  have left := earn_after first sub startH vacK a
  have right := earn_after second sub startJ vacL b
  omega

theorem covers_grouped (ih : Below G S) (root : RootedAt G p D)
    (count : (largeParts G D).card ≠ 1) (sep : Apart G A D) (out : p ∉ A)
    (c : Covers G A H J) (first : Reach G S I K) (second : Reach G S II L)
    (sub : insert p (A ∪ D) ⊆ S)
    (startH : K ∩ insert p (A ∪ D) = insert p H)
    (startJ : L ∩ insert p (A ∪ D) = insert p J)
    (vacK : S \ insert p (A ∪ D) ⊆ K) (vacL : S \ insert p (A ∪ D) ⊆ L) :
    alpha G A + alpha G D ≤ f G S I + f G S II := by
  obtain ⟨_, _, a, b, bound⟩ := c
  have left := rooted_batch_finish ih root count sep out a first sub startH vacK
  have right := rooted_batch_finish ih root count sep out b second sub startJ vacL
  omega

end FoolsSolitaire
