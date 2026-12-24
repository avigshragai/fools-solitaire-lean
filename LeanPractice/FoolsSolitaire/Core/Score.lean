module

public import LeanPractice.FoolsSolitaire.Core.Play

/-! # Terminal plays and optimal scores -/

@[expose] public section

namespace FoolsSolitaire

variable {b n : ℕ} {P : ℕ → Prop}

theorem le_maxCount (hn : n ≤ b) (h : P n) : n ≤ maxCount b P := by
  classical
  unfold maxCount
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), h⟩)

theorem maxCount_le (h : ∀ i, i ≤ b → P i → i ≤ n) : maxCount b P ≤ n := by
  classical
  unfold maxCount
  apply Finset.sup_le
  intro i hi
  obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi
  exact h i (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) hp

theorem maxCount_attained (hn : n ≤ b) (h : P n) : P (maxCount b P) := by
  classical
  have ne : ((Finset.range (b + 1)).filter P).Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), h⟩⟩
  obtain ⟨i, hi, eq⟩ := Finset.exists_mem_eq_sup _ ne id
  unfold maxCount
  rw [eq]
  exact (Finset.mem_filter.mp hi).2

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S H K L : Finset V} {x y : V}

/-- A reachable position with the most holes admits no further jump. -/
theorem exists_finish (G : SimpleGraph V) (valid : WellFormed S H) :
    ∃ K, Finish G S H K := by
  let counts := fun n => ∃ K, Reach G S H K ∧ K.card = n
  obtain ⟨K, play, eq⟩ := maxCount_attained (P := counts)
    (Finset.card_le_card valid) ⟨H, .refl valid, rfl⟩
  refine ⟨K, play, play.wellFormed.2, ?_⟩
  intro p q r legal
  have bound := le_maxCount (P := counts) (Finset.card_le_card legal.wellFormed_jump)
    ⟨_, play.tail legal.step, rfl⟩
  rw [legal.card_jump, ← eq] at bound
  exact Nat.not_succ_le_self _ bound

theorem Finish.le_f (h : Finish G S H K) : (pegs S K).card ≤ f G S H :=
  le_maxCount (Finset.card_le_card (Finset.sdiff_subset : pegs S K ⊆ S)) ⟨K, h, rfl⟩

theorem f_le (h : ∀ K, Finish G S H K → (pegs S K).card ≤ n) : f G S H ≤ n := by
  apply maxCount_le
  rintro _ _ ⟨K, finish, rfl⟩
  exact h K finish

theorem f_attained (G : SimpleGraph V) (valid : WellFormed S H) :
    ∃ K, Finish G S H K ∧ (pegs S K).card = f G S H := by
  obtain ⟨K, finish⟩ := exists_finish G valid
  unfold f
  exact maxCount_attained (P := fun n => ∃ L, Finish G S H L ∧ (pegs S L).card = n)
    (Finset.card_le_card (Finset.sdiff_subset : pegs S K ⊆ S))
    ⟨K, finish, rfl⟩

theorem Finish.prefix (finish : Finish G S K L) (play : Reach G S H K) :
    Finish G S H L :=
  ⟨play.trans finish.1, finish.2⟩

theorem Reach.f_le (play : Reach G S H K) : f G S K ≤ f G S H :=
  FoolsSolitaire.f_le fun _ finish => (finish.prefix play).le_f

theorem Terminal.eq_of_reach (t : Terminal G S H) (play : Reach G S H K) : K = H := by
  induction play with
  | refl _ => rfl
  | tail _ step ih =>
    rw [ih] at step
    obtain ⟨p, q, r, legal, _⟩ := step
    exact (t.2 p q r legal).elim

theorem Terminal.f_eq (t : Terminal G S H) : f G S H = (pegs S H).card := by
  refine le_antisymm (f_le ?_) (Finish.le_f ⟨.refl t.1, t⟩)
  intro K finish
  rw [t.eq_of_reach finish.1]

theorem f_all_holes (G : SimpleGraph V) (S : Finset V) : f G S S = 0 := by
  have t : Terminal G S S := ⟨Finset.Subset.refl _, fun _ _ _ h => by
    obtain ⟨_, hp, _, _, _, _, _, _, _, np, _⟩ := h
    exact np hp⟩
  simp [t.f_eq, pegs]

theorem f_full (G : SimpleGraph V) (S : Finset V) : f G S ∅ = S.card := by
  have t : Terminal G S ∅ := by simp [Terminal, WellFormed, Legal]
  simp [t.f_eq, pegs]

theorem f_full_edge (adj : G.Adj x y) : f G {x, y} ∅ = 2 := by
  simp [f_full, adj.ne]

theorem f_le_card (G : SimpleGraph V) (S H : Finset V) : f G S H ≤ S.card :=
  maxCount_le fun _ bound _ => bound

theorem f_le_F (G : SimpleGraph V) (hx : x ∈ S) : f G S {x} ≤ F G S :=
  le_maxCount (f_le_card G S {x}) ⟨x, hx, rfl⟩

theorem F_attained (G : SimpleGraph V) (hs : S.Nonempty) :
    ∃ x ∈ S, f G S {x} = F G S := by
  obtain ⟨x, hx⟩ := hs
  unfold F
  exact maxCount_attained (P := fun n => ∃ y ∈ S, f G S {y} = n)
    (f_le_card G S {x}) ⟨x, hx, rfl⟩

theorem F_le (h : ∀ x ∈ S, f G S {x} ≤ n) : F G S ≤ n := by
  apply maxCount_le
  rintro _ _ ⟨x, hx, rfl⟩
  exact h x hx

theorem F_empty (G : SimpleGraph V) : F G ∅ = 0 :=
  Nat.eq_zero_of_le_zero (F_le fun x hx => (Finset.notMem_empty x hx).elim)

end FoolsSolitaire
