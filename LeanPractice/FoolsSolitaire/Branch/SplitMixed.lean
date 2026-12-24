module

public import LeanPractice.FoolsSolitaire.Branch.Tools

/-! # Returns with one large component and bonuses on stars -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B : Finset V} {c x : V}

private theorem mixed_openings {p q r : V} (hc : c ∈ B) (hx : x ∉ B)
    (xc : G.Adj x c) (hp : p ∈ B) (hq : q ∈ B) (hr : r ∈ B)
    (cp : G.Adj c p) (pq : G.Adj p q) (cr : G.Adj c r)
    (qc : q ≠ c) (rp : r ≠ p) (rq : r ≠ q) :
    Reach G (insert x B) {x} {x, c, p, q} ∧
    Reach G (insert x B) {x} {x, c, q, r} := by
  have := cp.ne
  have := pq.ne
  have := cr.ne
  have first : Step G (insert x B) {x} {r, c} := by
    apply opening_step cr.symm xc.symm <;> first | grind | rw [jump_eq]; grind
  have second : Step G (insert x B) {r, c} {q, p, r} := by
    apply opening_step pq.symm cp.symm <;> first | grind | rw [jump_eq]; grind
  have opening := first.reach.tail second
  constructor
  · apply opening.tail
    apply opening_step xc cr <;> first | grind | rw [jump_eq]; grind
  · apply opening.tail
    apply opening_step xc cp <;> first | grind | rw [jump_eq]; grind

theorem split_mixed_return (B : Finset V) (conn : Connected G B) (_size : 2 ≤ B.card)
    (ih : Below G B) (hc : c ∈ B) (hx : x ∉ B) (xc : G.Adj x c)
    (one : (largeParts G (B \ {c})).card = 1)
    (single : ∃ r, {r} ∈ parts G (B \ {c})) :
    ∃ k, Return G B x c k ∧ alpha G (B \ {c}) ≤ 2 * k := by
  have restore : insert c (B \ {c}) = B := by grind
  have root : RootedAt G c (B \ {c}) := ⟨by simp, by rwa [restore]⟩
  obtain ⟨A, L, p, q, big, cp, edge, _, split, sep, _, ind⟩ := large_one root one
  obtain ⟨part, size⟩ := mem_largeParts.mp big
  obtain ⟨ca, sub, _⟩ := mem_parts_iff.mp part
  obtain ⟨r, sr⟩ := single
  obtain ⟨u, hu, cu⟩ := (rooted_iff.mp root).2 _ sr
  obtain rfl := Finset.mem_singleton.mp hu
  have rh := (mem_parts_iff.mp sr).2.1 (Finset.mem_singleton_self u)
  have out : u ∉ A := by
    intro inside
    obtain ⟨v, hv, uv⟩ := connected_neighbor ca size inside
    exact uv.ne (Finset.mem_singleton.mp ((mem_parts_iff.mp sr).2.2 u
      (Finset.mem_singleton_self _) v (sub hv) uv)).symm
  have ul : u ∈ L := (Finset.mem_union.mp (split ▸ rh : u ∈ A ∪ L)).resolve_left out
  have hp := edge.1
  have hq := edge.2.1
  obtain ⟨pb, _⟩ := Finset.mem_sdiff.mp (sub hp)
  obtain ⟨qb, qc⟩ := Finset.mem_sdiff.mp (sub hq)
  obtain ⟨first, second⟩ := mixed_openings hc hx xc pb qb (Finset.mem_sdiff.mp rh).1
    cp edge.2.2 cu (by simpa using qc) (by grind) (by grind)
  have pair := (below_piece ih ca (sub.trans Finset.sdiff_subset) hc (by grind) size).1
  have main : Covers G A {p, q} {q} := by
    apply covers_swap
    exact covers_opt ca (Finset.singleton_subset_iff.mpr hq)
      (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
      (by simp) (by simp) (letters_edge ca pair edge).2.2
  -- The first finish keeps all leaves and the second keeps all except u.
  have leaves : Covers G L ∅ {u} := by
    apply covers_fixed (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr ul)
    · simpa [pegs] using ind
    · exact ⟨Finset.sdiff_subset, fun a ha b hb =>
        ind.2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1⟩
    · have bound : alpha G L ≤ L.card := alpha_le fun _ h => Finset.card_le_card h.1
      simp only [pegs, Finset.sdiff_empty]
      omega
  obtain ⟨m, n, a, b, bound⟩ := covers_apart main leaves sep
  rw [← split] at a b bound
  have ph := sub hp
  have qh := sub hq
  by_cases good : alpha G (B \ {c}) ≤ m
  · have eq : ({x, c, p, q} : Finset V) ∩ (B \ {c}) = {p, q} ∪ ∅ := by grind
    rw [← eq] at a
    obtain ⟨k, ret, score⟩ := return_after hx hc first (by simp) (by simp) a
    exact ⟨k, ret, good.trans score⟩
  · have eq : ({x, c, q, u} : Finset V) ∩ (B \ {c}) = {q} ∪ {u} := by grind
    rw [← eq] at b
    obtain ⟨k, ret, score⟩ := return_after hx hc second (by simp) (by simp) b
    exact ⟨k, ret, by omega⟩

theorem branch_star (B : Finset V) (conn : Connected G B) (size : 2 ≤ B.card)
    (om : Omissible G B c) (zero : (largeParts G (B \ {c})).card = 0) :
    ∃ t ∈ B, G.Adj c t ∧ alpha G B + 1 ≤ f G B {c} + f G B {t} := by
  obtain ⟨t, ht, ct⟩ := connected_neighbor conn size om.1
  obtain ⟨ind, count, _⟩ := large_zero zero
  have fixed : Independent G B (pegs B {c}) := ⟨Finset.sdiff_subset, ind.2⟩
  have score := (fixed.terminal (Finset.singleton_subset_iff.mpr om.1)).f_eq
  have pos := f_positive G (Finset.singleton_subset_iff.mpr ht)
    ⟨c, Finset.mem_sdiff.mpr ⟨om.1, by simp [ct.ne]⟩⟩
  refine ⟨t, ht, ct, ?_⟩
  rw [score, pegs, ← count, om.alpha_sdiff]
  exact Nat.add_le_add_left pos _

end FoolsSolitaire
