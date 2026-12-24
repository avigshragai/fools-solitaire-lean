module

public import LeanPractice.FoolsSolitaire.Nested.OneSmall
public import LeanPractice.FoolsSolitaire.Nested.OneNear
public import LeanPractice.FoolsSolitaire.Nested.OneFarSingle
public import LeanPractice.FoolsSolitaire.Nested.OneFarGrouped

/-! # The nested inequality with just one good orientation (§4.4) -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {s t y : V}

theorem nested_one (h : BadQ G S s t y) (good : Good G S s t y)
    (rev : ¬ Good G S t s y) : False := by
  obtain ⟨A, B, w⟩ := badQ_wing h good
  have hy : y ∈ S \ {t} := by simp [h.hy, h.hty.symm]
  obtain ⟨Y, py, yy⟩ := part_exists G hy
  by_cases single : Y = {y}
  · exact one_small h w rev py yy single
  have size : 2 ≤ Y.card := by
    have sub := Finset.singleton_subset_iff.mpr yy
    have lt := Finset.card_lt_card (show ({y} : Finset V) ⊂ Y from
      ⟨sub, fun back => single (Finset.Subset.antisymm back sub)⟩)
    rw [Finset.card_singleton] at lt
    exact Nat.succ_le_of_lt lt
  have root : RootedAt G t (S \ {t}) := by
    have restore : insert t (S \ {t}) = S := by
      ext x
      by_cases hx : x = t <;> simp [hx, h.ht]
    exact ⟨by simp, by rw [restore]; exact h.conn⟩
  obtain ⟨p, z, tp, pz⟩ := rooted_pair root py size
  by_cases near : y ∈ ({p,z} : Finset V)
  · exact one_near h w rev py yy tp pz (by simpa using near)
  by_cases count : (largeParts G (off S t (S \ A) \ Y)).card = 1
  · exact one_far_single h w rev py yy tp pz near count
  · exact one_far_grouped h w rev py yy tp pz near count

end FoolsSolitaire
