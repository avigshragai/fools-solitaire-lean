module

public import LeanPractice.FoolsSolitaire.Nested.Orientation

/-! # The bridge and branches for a single good orientation -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B Y : Finset V} {s t y : V}

theorem one_layout (h : BadQ G S s t y) (w : Wing G S s t y A B)
    (rev : ¬ Good G S t s y) :
    let Hs := S \ A
    Edge G S s t ∧ (∀ z ∈ A, G.Adj s z → z = t) ∧ Hs ∈ parts G (S \ {t}) ∧
    ∀ Y ∈ parts G (S \ {t}), y ∈ Y →
      let D := off S t Hs \ Y
      S = insert t (Hs ∪ Y ∪ D) ∧ t ∉ Hs ∪ Y ∪ D ∧
      Apart G Hs Y ∧ Apart G Hs D ∧ Apart G Y D ∧
      Connected G Hs ∧ Connected G Y ∧ RootedAt G t Y ∧ RootedAt G t D := by
  have sm : s ∈ S \ {t} := by simp [h.hs, h.hst]
  have ym : y ∈ S \ {t} := by simp [h.hy, h.hty.symm]
  have only (z) (za : z ∈ A) (sz : G.Adj s z) : z = t := by
    rcases w.contact z za sz with eq | rfl
    · exact eq
    obtain ⟨C, hc, sc⟩ := part_exists G sm
    exact (rev ⟨C, hc, sc, (mem_parts_iff.mp hc).2.2 s sc _ ym sz⟩).elim
  obtain ⟨u, ua, v, hv, uv⟩ := part_contact h.conn
    (Finset.singleton_subset_iff.mpr h.hs) (Finset.singleton_nonempty s) w.part
  have vs := Finset.mem_singleton.mp hv
  subst v
  have st : G.Adj s t := (only u ua uv.symm) ▸ uv.symm
  have ch := (wing_side h w).1
  have ph : S \ A ∈ parts G (S \ {t}) := by
    refine mem_parts_iff.mpr ⟨ch, Finset.sdiff_subset_sdiff (Finset.Subset.refl S)
      (Finset.singleton_subset_iff.mpr w.ht), ?_⟩
    intro x hx z hz xz
    obtain ⟨xs, xa⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨zs, zt⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_sdiff.mpr ⟨zs, fun za => ?_⟩
    by_cases eq : x = s
    · subst x
      exact zt (Finset.mem_singleton.mpr (only z za xz))
    exact xa ((mem_parts_iff.mp w.part).2.2 z za x (by simp [xs, eq]) xz.symm)
  refine ⟨⟨h.hs, h.ht, st⟩, only, ph, ?_⟩
  intro Y py yy
  have sh : s ∈ S \ A := Finset.mem_sdiff.mpr
    ⟨h.hs, fun sa => (rooted_split h.conn h.hs w.part).2.2.1.1 sa⟩
  have sep := parts_separated G _ _ ph Y py (fun eq => rev ⟨Y, py, eq ▸ sh, yy⟩)
  obtain ⟨board, apart, rh, ro⟩ := rooted_split h.conn h.ht ph
  have po : Y ∈ parts G (off S t (S \ A)) := by
    obtain ⟨cy, sub, closed⟩ := mem_parts_iff.mp py
    refine mem_parts_iff.mpr ⟨cy, ?_, fun x hx z hz => closed x hx z (Finset.mem_sdiff.mp hz).1⟩
    exact fun x hx => Finset.mem_sdiff.mpr ⟨sub hx, Finset.disjoint_left.mp sep.1.symm hx⟩
  obtain ⟨_, split, yd⟩ := part_split po
  obtain ⟨ry, rd⟩ := rooted_peel ro yd split
  rw [split] at apart board
  rw [← Finset.union_assoc] at board
  exact ⟨board, by simp only [Finset.mem_union, not_or]; exact ⟨⟨rh.1, ry.1⟩, rd.1⟩,
    sep, (apart_union_right.mp apart).2,
    yd, ch, (mem_parts_iff.mp py).1, ry, rd⟩

theorem one_extra_omitted (h : BadQ G S s t y) (w : Wing G S s t y A B)
    (rev : ¬ Good G S t s y) (py : Y ∈ parts G (S \ {t})) (yy : y ∈ Y)
    (count : (largeParts G (off S t (S \ A) \ Y)).card = 1) :
    ∀ I, MaximumIndependent G S I → t ∉ I := by
  obtain ⟨_, _, _, layout⟩ := one_layout h w rev
  obtain ⟨board, out, _, hd, yd, _⟩ := layout Y py yy
  obtain ⟨C, hc⟩ := Finset.card_eq_one.mp count
  obtain ⟨pc, size⟩ := mem_largeParts.mp (hc.symm ▸ Finset.mem_singleton_self C :
    C ∈ largeParts G (off S t (S \ A) \ Y))
  have sub := (part_split pc).1
  have big : C ∈ largeParts G (S \ {t}) := by
    have split : S \ {t} = (S \ A) ∪ Y ∪ (off S t (S \ A) \ Y) := by
      have del (T : Finset V) (ht : t ∉ T) : insert t T \ {t} = T := by
        ext x
        by_cases e : x = t <;> simp [e, ht]
      exact (congrArg (fun T => T \ {t}) board).trans (del _ out)
    rw [mem_largeParts, split, parts_apart (apart_union_left.mpr ⟨hd, yd⟩)]
    exact ⟨Finset.mem_union_right _ pc, size⟩
  have sh : s ∈ S \ A := Finset.mem_sdiff.mpr
    ⟨h.hs, fun sa => (rooted_split h.conn h.hs w.part).2.2.1.1 sa⟩
  exact badQ_omitted (badQ_swap h) big (fun sc => Finset.disjoint_left.mp hd.1 sh (sub sc))
    (fun yc => Finset.disjoint_left.mp yd.1 yy (sub yc))

theorem one_y_omissible (h : BadQ G S s t y) (py : Y ∈ parts G (S \ {t}))
    (single : Y = {y}) : Omissible G S t := by
  by_contra no
  have size := compulsory_part_card_ge_two h.conn ((compulsory_iff h.ht).mpr no) py
  simp [single] at size

end FoolsSolitaire
