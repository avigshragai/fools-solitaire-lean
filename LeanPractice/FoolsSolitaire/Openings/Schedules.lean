module

public import LeanPractice.FoolsSolitaire.Openings.Pair
public import LeanPractice.FoolsSolitaire.Openings.Triple

/-! # Grouping separated branches at a shared vacancy -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V}
  {C R : Finset (Finset V)} {A B : Finset V}

private theorem restrict_family (sep : Separated G C) (out : p ∉ carrier C)
    (sub : R ⊆ C) : Separated G R ∧ p ∉ carrier R := by
  refine ⟨fun X hx Y hy => sep X (sub hx) Y (sub hy), ?_⟩
  intro hp
  obtain ⟨D, hd, hp⟩ := Finset.mem_biUnion.mp hp
  exact out (Finset.mem_biUnion.mpr ⟨D, sub hd, hp⟩)

private theorem append_rest {k : ℕ} (sep : Separated G C)
    (ha : A ∈ C) (hb : B ∈ C) (ne : A ≠ B)
    (pair : Batch G p (A ∪ B) (alpha G A + alpha G B + k))
    (rest : Batch G p (carrier ((C.erase A).erase B))
      (∑ D ∈ (C.erase A).erase B, alpha G D)) :
    Batch G p (carrier C) ((∑ D ∈ C, alpha G D) + k) := by
  let T := (C.erase A).erase B
  have hb' := Finset.mem_erase.mpr ⟨ne.symm, hb⟩
  have split : C = insert A (insert B T) := by
    unfold T
    rw [Finset.insert_erase hb', Finset.insert_erase ha]
  have apart : ∀ D ∈ T, Disjoint (A ∪ B) D ∧
      ∀ x ∈ A ∪ B, ∀ y ∈ D, ¬ G.Adj x y := by
    intro D hd
    obtain ⟨db, hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨da, hd⟩ := Finset.mem_erase.mp hd
    have ad := sep A ha D hd da.symm
    have bd := sep B hb D hd db.symm
    refine ⟨Finset.disjoint_union_left.mpr ⟨ad.1, bd.1⟩, ?_⟩
    intro x hx
    exact (Finset.mem_union.mp hx).elim (ad.2 x) (bd.2 x)
  have disj : Disjoint (A ∪ B) (carrier T) := by
    rw [carrier, Finset.disjoint_biUnion_right]
    exact fun D hd => (apart D hd).1
  have cross : ∀ x ∈ A ∪ B, ∀ y ∈ carrier T, ¬ G.Adj x y := by
    intro x hx y hy
    obtain ⟨D, hd, hy⟩ := Finset.mem_biUnion.mp hy
    exact (apart D hd).2 x hx y hy
  have board : carrier C = A ∪ B ∪ carrier T := by rw [split]; ext; simp [carrier]
  have score : (∑ D ∈ C, alpha G D) = alpha G A + (alpha G B + ∑ D ∈ T, alpha G D) := by
    rw [split, Finset.sum_insert (show A ∉ insert B T by simp [T, ne]),
      Finset.sum_insert (show B ∉ T by simp [T])]
  rw [board, score]
  exact batch_mono (batch_combine pair rest disj cross) (by unfold T; omega)

theorem groupable_batch (sep : Separated G C) (out : p ∉ carrier C)
    (conn : ∀ D ∈ C, Connected G D) (size : ∀ D ∈ C, 2 ≤ D.card)
    (touch : ∀ D ∈ C, ∃ u ∈ D, G.Adj p u) (bound : ∀ D ∈ C, PairBound G D)
    (count : C.card ≠ 1) :
    Batch G p (carrier C) (∑ D ∈ C, alpha G D) := by
  revert sep out conn size touch bound count
  generalize h : C.card = n
  induction n using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    intro sep out conn size touch bound count
    subst n
    by_cases empty : C.card = 0
    · obtain rfl := Finset.card_eq_zero.mp empty
      refine ⟨out, {p}, Reach.refl (by simp [WellFormed]), by simp, ?_, ?_⟩
      · simp [Independent, pegs, carrier]
      · simp
    have contact : ∀ D ∈ C, p ∉ D ∧ ∃ u v, G.Adj p u ∧ Edge G D u v := by
      intro D hd
      obtain ⟨u, hu, adj⟩ := touch D hd
      obtain ⟨v, hv, edge⟩ := connected_neighbor (conn D hd) (size D hd) hu
      exact ⟨fun hp => out (Finset.mem_biUnion.mpr ⟨D, hd, hp⟩), u, v, adj, hu, hv, edge⟩
    by_cases three : C.card = 3
    · obtain ⟨A, B, D, ab, ad, bd, rfl⟩ := Finset.card_eq_three.mp three
      have ha : A ∈ ({A, B, D} : Finset (Finset V)) := by simp
      have hb : B ∈ ({A, B, D} : Finset (Finset V)) := by simp
      have hd : D ∈ ({A, B, D} : Finset (Finset V)) := by simp
      obtain ⟨pa, a, v, ea, av⟩ := contact A ha
      obtain ⟨pb, b, w, eb, bw⟩ := contact B hb
      obtain ⟨pd, d, z, ed, dz⟩ := contact D hd
      obtain ⟨dab, cab⟩ := sep A ha B hb ab
      obtain ⟨dbd, cbd⟩ := sep B hb D hd bd
      obtain ⟨dda, cda⟩ := sep D hd A ha ad.symm
      have board : carrier {A, B, D} = A ∪ B ∪ D := by ext; simp [carrier]
      rw [board, Finset.sum_insert (by simp [ab, ad]), Finset.sum_insert (by simp [bd]),
        Finset.sum_singleton, ← Nat.add_assoc]
      exact triple_batch (conn A ha) (conn B hb) (conn D hd) dab dbd dda cab cbd cda
        pa pb pd ea eb ed av bw dz (bound A ha) (bound B hb) (bound D hd)
    obtain ⟨A, ha, B, hb, ne⟩ := Finset.one_lt_card.mp (show 1 < C.card by omega)
    obtain ⟨pa, a, v, ea, av⟩ := contact A ha
    obtain ⟨pb, b, w, eb, bw⟩ := contact B hb
    obtain ⟨disj, cross⟩ := sep A ha B hb ne
    have pair := pair_batch (conn A ha) (conn B hb) disj cross pa pb ea eb av bw
      (bound A ha) (bound B hb)
    by_cases two : C.card = 2
    · have eq : ({A, B} : Finset (Finset V)) = C := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro X hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ha
          · exact (Finset.mem_singleton.mp hx).symm ▸ hb
        · exact le_of_eq (two.trans (Finset.card_pair_eq_two_iff.mpr ne).symm)
      have board : carrier {A, B} = A ∪ B := by ext; simp [carrier]
      rw [← eq, board, Finset.sum_insert (by simp [ne]), Finset.sum_singleton]
      exact pair
    have large : 4 ≤ C.card := by omega
    let T := (C.erase A).erase B
    have sub : T ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have card : T.card = C.card - 2 := by
      unfold T
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm, hb⟩),
        Finset.card_erase_of_mem ha, Nat.sub_sub]
    obtain ⟨st, pt⟩ := restrict_family sep out sub
    have rest := ih T.card (by omega) rfl st pt (fun D hd => conn D (sub hd))
      (fun D hd => size D (sub hd)) (fun D hd => touch D (sub hd))
      (fun D hd => bound D (sub hd)) (by omega)
    exact append_rest (k := 0) sep ha hb ne pair rest

theorem groupable_bonus {a b v w : V} (sep : Separated G C) (out : p ∉ carrier C)
    (conn : ∀ D ∈ C, Connected G D) (size : ∀ D ∈ C, 2 ≤ D.card)
    (touch : ∀ D ∈ C, ∃ u ∈ D, G.Adj p u) (bound : ∀ D ∈ C, PairBound G D)
    (ha : A ∈ C) (hb : B ∈ C) (ne : A ≠ B)
    (ea : G.Adj p a) (eb : G.Adj p b) (av : Edge G A a v) (bw : Edge G B b w)
    (bonusA : alpha G A + 1 ≤ f G A {a} + f G A {v})
    (bonusB : alpha G B + 1 ≤ f G B {b} + f G B {w})
    (count : ((C.erase A).erase B).card ≠ 1) :
    Batch G p (carrier C) ((∑ D ∈ C, alpha G D) + 2) := by
  have sub : (C.erase A).erase B ⊆ C :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨st, pt⟩ := restrict_family sep out sub
  have rest := groupable_batch st pt (fun D hd => conn D (sub hd))
    (fun D hd => size D (sub hd)) (fun D hd => touch D (sub hd))
    (fun D hd => bound D (sub hd)) count
  obtain ⟨disj, cross⟩ := sep A ha B hb ne
  have outside : ∀ D ∈ C, p ∉ D :=
    fun D hd hp => out (Finset.mem_biUnion.mpr ⟨D, hd, hp⟩)
  exact append_rest sep ha hb ne (pair_batch_bonus (conn A ha) (conn B hb) disj cross
    (outside A ha) (outside B hb) ea eb av bw bonusA bonusB) rest

end FoolsSolitaire
