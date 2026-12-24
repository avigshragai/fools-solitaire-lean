module

public import LeanPractice.FoolsSolitaire.Cycle.Arms

/-! # Finishes when the marked vertex lies outside the chosen arm -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A Y B L H J K M U W : Finset V} {x y a b d w : V}

variable (bad : BadP G S x y) (arm : PickArm G S x a b d w A)
  (out : y ∉ A) (part : Y ∈ parts G (S \ {d})) (hy : y ∈ Y)

include bad arm out part hy

theorem detached_layout :
    let D := off S d A \ Y
    S \ {d} = A ∪ Y ∪ D ∧ Apart G A Y ∧ Apart G A D ∧ Apart G Y D ∧
    RootedAt G d Y ∧ RootedAt G d D ∧ Connected G A ∧ Connected G Y ∧
    alpha G S = alpha G A + alpha G Y + alpha G D := by
  let D := off S d A \ Y
  obtain ⟨_, sep, _, root⟩ := rooted_split bad.conn arm.hd arm.part
  have split : S \ {d} = A ∪ off S d A := (part_split arm.part).2.1
  have ay := parts_separated G _ A arm.part Y part (fun e => out (e.symm ▸ hy))
  have py : Y ∈ parts G (off S d A) := by
    obtain ⟨conn, sub, closed⟩ := mem_parts_iff.mp part
    refine mem_parts_iff.mpr ⟨conn, fun z hz => Finset.mem_sdiff.mpr
      ⟨sub hz, fun ha => Finset.disjoint_left.mp ay.1 ha hz⟩, ?_⟩
    exact fun u hu v hv => closed u hu v (Finset.mem_sdiff.mp hv).1
  obtain ⟨_, rest, yd⟩ := part_split py
  obtain ⟨ry, rd⟩ := rooted_peel root yd rest
  have ad : Apart G A D := apart_subset_right sep Finset.sdiff_subset
  have board : S \ {d} = A ∪ Y ∪ D := split.trans (by rw [rest, ← Finset.union_assoc])
  refine ⟨board, ay, ad, yd, ry, rd, (mem_parts_iff.mp arm.part).1,
    (mem_parts_iff.mp part).1, ?_⟩
  rw [← arm.omissible.alpha_sdiff, board, alpha_apart (apart_union_left.mpr ⟨ad, yd⟩),
    alpha_apart ay]

theorem detached_group_union (count : (largeParts G (off S d A \ Y)).card ≠ 1)
    (cover : Covers G (A ∪ Y) H J)
    (first : Reach G S {x} (insert d H)) (second : Reach G S {x,y} (insert d J)) :
    False := by
  obtain ⟨split, ay, ad, yd, ry, rd, _, _, score⟩ := detached_layout bad arm out part hy
  have board : S = insert d (A ∪ Y ∪ (off S d A \ Y)) := by
    rw [← split]
    have hd := arm.hd
    ext
    grind
  have da : d ∉ A := fun ha => (Finset.mem_sdiff.mp ((part_split arm.part).1 ha)).2
    (Finset.mem_singleton_self _)
  rw [← alpha_apart ay] at score
  refine badP_group bad rd count (apart_union_left.mpr ⟨ad, yd⟩) (by simp [da, ry.1])
    cover first second board.ge ?_ ?_ ?_ ?_ score.le
  · rw [← board, Finset.inter_eq_left.mpr first.wellFormed.2]
  · rw [← board, Finset.inter_eq_left.mpr second.wellFormed.2]
  · rw [← board]; simp
  · rw [← board]; simp

theorem detached_group (count : (largeParts G (off S d A \ Y)).card ≠ 1)
    (ca : Covers G A H J) (cy : Covers G Y K M)
    (first : Reach G S {x} (insert d (H ∪ K)))
    (second : Reach G S {x,y} (insert d (J ∪ M))) : False :=
  detached_group_union bad arm out part hy count
    (covers_apart ca cy (detached_layout bad arm out part hy).2.1) first second

theorem detached_extra_union (rest : off S d A \ Y = B ∪ L)
    (bl : Apart G B L) (ind : Independent G L L)
    (cover : Covers G (A ∪ Y) H J) (cb : Covers G B U W)
    (first : Reach G S {x} (insert d (H ∪ U)))
    (second : Reach G S {x,y} (insert d (J ∪ W))) : False := by
  obtain ⟨split, _, ad, yd, _⟩ := detached_layout bad arm out part hy
  have sep := apart_union_left.mpr ⟨ad, yd⟩
  rw [rest] at split sep
  have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  have fixed : Covers G L ∅ ∅ := covers_fixed (by simp [WellFormed]) (by simp [WellFormed])
    (by simpa [pegs] using ind) (by simpa [pegs] using ind)
    (by simp only [pegs, Finset.sdiff_empty]; omega)
  have allCover := covers_apart cover (covers_apart cb fixed bl) sep
  rw [Finset.union_empty, Finset.union_empty, ← split] at allCover
  obtain ⟨m, n, left, right, score⟩ := allCover
  have hs : H ∪ U ⊆ S \ {d} := left.choose_spec.1.wellFormed.1
  have js : J ∪ W ⊆ S \ {d} := right.choose_spec.1.wellFormed.1
  exact badP_close bad first second Finset.sdiff_subset (by grind) (by grind)
    (by grind) (by grind) ⟨m, n, left, right, score⟩ arm.omissible.alpha_sdiff.ge

theorem detached_extra (rest : off S d A \ Y = B ∪ L)
    (bl : Apart G B L) (ind : Independent G L L)
    (ca : Covers G A H J) (cy : Covers G Y K M) (cb : Covers G B U W)
    (first : Reach G S {x} (insert d (H ∪ K ∪ U)))
    (second : Reach G S {x,y} (insert d (J ∪ M ∪ W))) : False :=
  detached_extra_union bad arm out part hy rest bl ind
    (covers_apart ca cy (detached_layout bad arm out part hy).2.1) cb first second

end FoolsSolitaire
