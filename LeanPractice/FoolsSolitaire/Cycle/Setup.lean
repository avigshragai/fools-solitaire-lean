module

public import LeanPractice.FoolsSolitaire.Core.Covers
public import LeanPractice.FoolsSolitaire.Prescribed.Geometry

/-! # Comparing openings along a cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A D H J K L : Finset V} {x y u v p : V}

def Near (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  G.Adj u v ∨ ∃ r ∈ S, G.Adj u r ∧ G.Adj r v

structure BadP (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop where
  conn : Connected G S
  below : Below G S
  hx : x ∈ S
  hy : y ∈ S
  ne : x ≠ y
  fail : ¬ P G S x y

theorem opening_step {a b d : V} (ab : G.Adj a b) (bd : G.Adj b d)
    (ha : a ∈ S) (hb : b ∈ S) (valid : H ⊆ S) (free : a ∉ H) (mid : b ∉ H)
    (hole : d ∈ H) (eq : jump H a b d = J) : Step G S H J :=
  ⟨a, b, d, ⟨valid, ha, hb, valid hole, ab.ne, by grind, bd.ne, ab, bd, free, mid, hole⟩,
    eq.symm⟩

theorem near_cover (conn : Connected G D) (pair : PairBound G D)
    (hu : u ∈ D) (hv : v ∈ D) (ne : u ≠ v) (near : Near G D u v) :
    Covers G D {u} {v} := by
  refine covers_opt conn (Finset.singleton_subset_iff.mpr hu)
    (Finset.singleton_subset_iff.mpr hv) (by simp) (by simp) ?_
  rcases near with uv | ⟨r, hr, ur, rv⟩
  · exact (letters_edge conn pair ⟨hu, hv, uv⟩).1
  · exact letters_distance_two pair hu hv ne hr ur rv

theorem badP_close (bad : BadP G S x y)
    (first : Reach G S {x} K) (second : Reach G S {x, y} L) (sub : D ⊆ S)
    (startH : K ∩ D = H) (startJ : L ∩ D = J)
    (vacK : S \ D ⊆ K) (vacL : S \ D ⊆ L) (c : Covers G D H J)
    (bound : alpha G S ≤ alpha G D) : False :=
  bad.fail ⟨bad.hx, bad.hy, bad.ne,
    bound.trans (covers_after first second sub startH startJ vacK vacL c)⟩

theorem badP_group (bad : BadP G S x y) (root : RootedAt G p D)
    (count : (largeParts G D).card ≠ 1) (sep : Apart G A D) (out : p ∉ A)
    (c : Covers G A H J) (first : Reach G S {x} K) (second : Reach G S {x, y} L)
    (sub : insert p (A ∪ D) ⊆ S)
    (startH : K ∩ insert p (A ∪ D) = insert p H)
    (startJ : L ∩ insert p (A ∪ D) = insert p J)
    (vacK : S \ insert p (A ∪ D) ⊆ K) (vacL : S \ insert p (A ∪ D) ⊆ L)
    (bound : alpha G S ≤ alpha G A + alpha G D) : False :=
  bad.fail ⟨bad.hx, bad.hy, bad.ne, bound.trans
    (covers_grouped bad.below root count sep out c first second sub startH startJ vacK vacL)⟩

theorem f_positive (G : SimpleGraph V) (valid : WellFormed S H)
    (peg : (pegs S H).Nonempty) : 0 < f G S H := by
  obtain ⟨K, ⟨play, _⟩, score⟩ := f_attained G valid
  rw [← score, Finset.card_pos]
  clear score
  induction play with
  | refl => exact peg
  | tail _ step _ =>
    obtain ⟨a, b, d, ⟨_, _, _, hd, _, ad, bd, _⟩, rfl⟩ := step
    exact ⟨d, Finset.mem_sdiff.mpr ⟨hd, by simp [jump, ad.symm, bd.symm]⟩⟩

end FoolsSolitaire
