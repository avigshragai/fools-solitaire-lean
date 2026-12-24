module

public import LeanPractice.FoolsSolitaire.Bridges.Bonus
public import LeanPractice.FoolsSolitaire.Openings.Schedules

/-! # Two bonus branches in a single opening -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V} {x y : V}

theorem bridge_bonus_batch (ctx : BridgeCase G S x y A) (comp : Compulsory G S x)
    (many : 2 ≤ (largeParts G (off S x A)).card) :
    let U := if (largeParts G (off S x A)).card = 3 then S \ {x} else off S x A
    Batch G x U (alpha G U + 2) := by
  intro U
  obtain ⟨_, _, rt, _, rd, _⟩ := bridge_layout ctx
  have big := (bridge_compulsory ctx comp).1
  have lift := fun B (hb : B ∈ parts G (off S x A)) => (bridge_unmarked ctx hb).1
  have layout : RootedAt G x U ∧ parts G (off S x A) ⊆ parts G U ∧
      parts G U ⊆ parts G (S \ {x}) ∧ (largeParts G U).card ≠ 3 := by
    unfold U
    split
    · refine ⟨rt, fun {B} => lift B, Finset.Subset.refl _, ?_⟩
      rw [bridge_counts ctx, ite_eq_left (big A ctx.part)]
      omega
    · exact ⟨rd, Finset.Subset.refl _, fun {B} => lift B, by assumption⟩
  obtain ⟨root, incl, sub, count⟩ := layout
  have size := fun B (hb : B ∈ parts G U) => big B (sub hb)
  have allLarge : largeParts G U = parts G U := by
    ext B
    exact mem_largeParts.trans ⟨And.left, fun h => ⟨h, size B h⟩⟩
  rw [allLarge] at count
  obtain ⟨B, hb, C, hc, ne⟩ := Finset.one_lt_card.mp many
  have bu := incl (mem_largeParts.mp hb).1
  have cu := incl (mem_largeParts.mp hc).1
  obtain ⟨b, v, xb, bv, _, bonusB⟩ := bridge_budget ctx hb
  obtain ⟨c, w, xc, cw, _, bonusC⟩ := bridge_budget ctx hc
  have bound : ∀ D ∈ parts G U, PairBound G D := by
    intro D hd
    obtain ⟨conn, ds, _⟩ := mem_parts_iff.mp (sub hd)
    exact (below_piece ctx.bad.below conn (ds.trans Finset.sdiff_subset) ctx.bad.hx
      (fun h => (Finset.mem_sdiff.mp (ds h)).2 (by simp)) (size D hd)).1
  have rest : (((parts G U).erase B).erase C).card ≠ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm, cu⟩),
      Finset.card_erase_of_mem bu]
    omega
  have out : x ∉ carrier (parts G U) := by rw [carrier_parts]; exact root.1
  simpa only [carrier_parts, ← alpha_parts] using
    groupable_bonus (parts_separated G U) out (fun _ hd => (mem_parts_iff.mp hd).1)
      size (rooted_iff.mp root).2 bound bu cu ne xb xc bv cw (bonusB comp) (bonusC comp) rest

theorem bridge_many (ctx : BridgeCase G S x y A)
    (many : 2 ≤ (largeParts G (off S x A)).card) : False := by
  have first := bridge_first ctx (by rw [bridge_counts ctx]; split <;> omega)
  have second := (bridge_second ctx (by omega)).2
  refine ctx.bad.fail ⟨ctx.bad.hx, ctx.bad.hy, ctx.bad.ne, ?_⟩
  by_cases om : Omissible G S x
  · rw [← om.alpha_sdiff]
    omega
  have comp := (compulsory_iff ctx.bad.hx).mpr om
  have batch := bridge_bonus_batch ctx comp many
  have total : 2 * (f G S {x} + f G S {x, y}) ≥ 2 * alpha G (S \ {x}) + 1 := by
    by_cases three : (largeParts G (off S x A)).card = 3
    · simp only [ite_eq_left three] at batch
      obtain ⟨_, K, play, hole, ind, score⟩ := batch
      have restore : insert x (S \ {x}) = S := by have := ctx.bad.hx; grind
      rw [restore] at play
      have eq : pegs (S \ {x}) K = pegs S K := by unfold pegs; grind
      rw [eq] at ind score
      have improved := earn_after_full (.refl play.wellFormed.1)
        ⟨K, play, ⟨Finset.sdiff_subset, ind.2⟩, score⟩
      omega
    · simp only [ite_eq_right three] at batch
      obtain ⟨board, sep, ra, _⟩ := rooted_split ctx.bad.conn ctx.bad.hx ctx.part
      obtain ⟨conn, sub, _⟩ := mem_parts_iff.mp ctx.part
      have ih := below_piece ctx.bad.below conn (sub.trans Finset.sdiff_subset)
        ctx.bad.hx ra.1 ((bridge_compulsory ctx comp).1 A ctx.part)
      have localBound := (ih.2.1.1 y ctx.mark).2
      have earn := earn_opt conn (Finset.singleton_subset_iff.mpr ctx.mark)
        (.inl (Finset.singleton_nonempty y))
      have combined := earn_batch batch earn sep ra.1
      rw [← board] at combined
      have valid : ({x, y} : Finset V) ⊆ S :=
        Finset.insert_subset ctx.bad.hx (Finset.singleton_subset_iff.mpr ctx.bad.hy)
      have improved := earn_after_full (.refl valid) combined
      obtain ⟨_, _, _, _, _, _, eq, _⟩ := bridge_layout ctx
      omega
  rw [alpha_delete_compulsory comp]
  omega

end FoolsSolitaire
