module

public import LeanPractice.FoolsSolitaire.Branch.Tools

/-! # Branches with two contacts in a connected remainder -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B : Finset V} {c x i r q : V}

private theorem contacts_play (hx : x ∉ B) (hc : c ∈ B) (xc : G.Adj x c)
    (hi : i ∈ B \ {c}) (hr : r ∈ B \ {c}) (hq : q ∈ B \ {c})
    (ir : i ≠ r) (iq : i ≠ q) (ci : G.Adj c i) (cr : G.Adj c r) (rq : G.Adj r q) :
    Reach G (insert x B) {x} {x, c, r, q} := by
  have first : Step G (insert x B) {x} {i, c} := by
    apply opening_step ci.symm xc.symm <;> first | grind | rw [jump_eq]; grind
  have second : Step G (insert x B) {i, c} {q, r, i} := by
    apply opening_step rq.symm cr.symm <;> first | grind | rw [jump_eq]; grind
  refine (first.reach.tail second).tail ?_
  apply opening_step xc ci <;> first | grind | rw [jump_eq]; grind

theorem branch_two_contacts (B : Finset V) (_conn : Connected G B) (below : Below G B)
    (omitC : Omissible G B c) (hx : x ∉ B) (xc : G.Adj x c)
    (conn : Connected G (B \ {c})) (hi : i ∈ B \ {c}) (hr : r ∈ B \ {c})
    (ir : i ≠ r) (ci : G.Adj c i) (cr : G.Adj c r) : BranchCase G B c x := by
  have hc := omitC.1
  have eq := omitC.alpha_sdiff
  by_cases large : 3 ≤ (B \ {c}).card
  · obtain ⟨a, ha, b, hb, q, hq, ab, aq, ca, cb, bq⟩ :
        ∃ a ∈ B \ {c}, ∃ b ∈ B \ {c}, ∃ q ∈ B \ {c},
          a ≠ b ∧ a ≠ q ∧ G.Adj c a ∧ G.Adj c b ∧ G.Adj b q := by
      rcases contact_exchange conn large hi hr ir with ⟨q, hq, qi, rq⟩ | ⟨q, hq, qr, iq⟩
      · exact ⟨i, hi, r, hr, q, hq, ir, qi.symm, ci, cr, rq⟩
      · exact ⟨r, hr, i, hi, q, hq, ir.symm, qr.symm, cr, ci, iq⟩
    have play := contacts_play hx hc xc ha hb hq ab aq ca cb bq
    have opt := earn_opt (H := {b, q}) conn (by unfold WellFormed; grind) (by simp)
    have holes : ({x, c, b, q} : Finset V) ∩ (B \ {c}) = {b, q} := by grind
    obtain ⟨k, ret, score⟩ := return_after hx hc play (by simp) (by simp)
      (by rw [holes]; exact opt : Earn G (B \ {c}) _ (2 * f G (B \ {c}) {b, q}))
    have pair := (below_piece below conn Finset.sdiff_subset hc (by simp) (by omega)).1
    have bound := (pairBound_apply pair hb hq bq.ne).2.2.2
    by_cases enough : alpha G B ≤ 2 * k
    · exact .inl ⟨k, ret, enough⟩
    · exact .inr (.inr ⟨conn, a, ha, b, hb, q, hq, ab, aq, bq.ne, ca, cb, bq, by omega⟩)
  · have board : ({i, r} : Finset V) = B \ {c} :=
      Finset.eq_of_subset_of_card_le (by grind) (by rw [Finset.card_pair ir]; omega)
    have adj : G.Adj i r := by
      rw [← board] at conn
      obtain ⟨u, hu, v, hv, out, uv⟩ := conn.2 {i} (by simp) (by simp) (by grind)
      have ui : u = i := by grind
      have vr : v = r := by grind
      exact ui ▸ vr ▸ uv
    rw [← board, (k2_scores adj).2.2] at eq
    have ib := (Finset.mem_sdiff.mp hi).1
    have pc := f_positive (S := B) (H := {c}) G (by simp [WellFormed, hc])
      ⟨i, by simp [pegs, ib, ci.ne.symm]⟩
    have pi := f_positive (S := B) (H := {i}) G (by simp [WellFormed, ib])
      ⟨c, by simp [pegs, hc, ci.ne]⟩
    exact .inr (.inl ⟨i, ib, ci, by omega⟩)

end FoolsSolitaire
