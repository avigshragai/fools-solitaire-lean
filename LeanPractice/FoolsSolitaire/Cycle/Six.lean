module

public import LeanPractice.FoolsSolitaire.Cycle.SixCenter
public import LeanPractice.FoolsSolitaire.Cycle.SixOpen

/-! # Closing both deferred directions of a six-cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A E B L H J : Finset V} {x y a b z t : V}

private theorem keep_singles (sep : Apart G B L) (ind : Independent G L L)
    (play : Covers G B H J) : Covers G (B ∪ L) H J := by
  have bound : alpha G L ≤ L.card := alpha_le fun _ hi => Finset.card_le_card hi.1
  have fixed : Covers G L ∅ ∅ := covers_fixed (by simp [WellFormed]) (by simp [WellFormed])
    (by simpa [pegs] using ind) (by simpa [pegs] using ind)
    (by simp only [pegs, Finset.sdiff_empty]; omega)
  simpa using covers_apart play fixed sep

private theorem close_six (bad : BadP G S x y) (h : Deferred G S x y a b A)
    (j : Deferred G S x y z t E) (cover : Covers G (S \ {b,t}) H J)
    (first : Reach G S {x} (insert b (insert t H)))
    (second : Reach G S {x,y} (insert b (insert t J))) : False := by
  obtain ⟨m,n,left,right,score⟩ := cover
  have hs : H ⊆ S \ {b,t} := left.choose_spec.1.wellFormed.1
  have js : J ⊆ S \ {b,t} := right.choose_spec.1.wellFormed.1
  refine badP_close bad first second Finset.sdiff_subset ?_ ?_ ?_ ?_
    ⟨m,n,left,right,score⟩ (deferred_alpha h j).le
  · ext; simp; grind
  · ext; simp; grind
  · intro v hv; simp at hv ⊢; grind
  · intro v hv; simp at hv ⊢; grind

theorem cycle_six (bad : BadP G S x y)
    (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t}) : False := by
  obtain ⟨split, md, mf, df, mx, ma, mz, my, kd, kf, rd, rf, _⟩ := deferred_layout bad h j dis
  obtain ⟨B, R, c, d, bigB, bc, ⟨hc, hd, cd⟩, _, dr, br, _, ir⟩ := large_one rd kd
  obtain ⟨C, T, e, f, bigC, te, ⟨he, hf, ef⟩, _, ft, ct, _, it⟩ := large_one rf kf
  obtain ⟨pb, sizeB⟩ := mem_largeParts.mp bigB
  obtain ⟨pc, sizeC⟩ := mem_largeParts.mp bigC
  obtain ⟨cb, sb, _⟩ := mem_parts_iff.mp pb
  obtain ⟨cc, sc, _⟩ := mem_parts_iff.mp pc
  have pairB := (below_piece bad.below cb
    (sb.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)) h.hb
    (fun hv => rd.1 (sb hv)) sizeB).1
  have pairC := (below_piece bad.below cc
    (sc.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)) j.hb
    (fun hv => rf.1 (sc hv)) sizeC).1
  have right := keep_singles ct it (near_cover cc pairC hf he ef.symm.ne (.inl ef.symm))
  rw [← ft] at right
  have sep := apart_union_left.mpr ⟨mf, df⟩
  obtain ⟨Y, py, hy⟩ := part_exists G my
  by_cases small : x ∈ Y ∨ Y = {y}
  · have center := six_center_small bad h j dis py hy small
    have left := keep_singles br ir (covers_pair cb (pairBound_apply pairB hc hd cd.ne))
    rw [← dr] at left
    have cover := covers_apart (covers_apart center left md) right sep
    rw [← split] at cover
    obtain ⟨i, ii⟩ := six_open_small bad h j dis bigB bigC hc hd bc cd he hf te ef
    exact close_six bad h j cover (by simpa using i) (by convert ii using 1; ext; simp; grind)
  obtain ⟨out, many⟩ := not_or.mp small
  obtain ⟨u, hu, yu, center⟩ := six_center_large bad h j dis py hy out many
  have um := (part_split py).1 hu
  have ux : u ≠ x := fun eq => out (eq ▸ hu)
  have ua : u ≠ a := fun eq => out ((mem_parts_iff.mp py).2.2 a (eq ▸ hu) x mx h.xa.symm)
  have uz : u ≠ z := fun eq => out ((mem_parts_iff.mp py).2.2 z (eq ▸ hu) x mx j.xa.symm)
  have left := keep_singles br ir (near_cover cb pairB hc hd cd.ne (.inl cd))
  rw [← dr] at left
  have cover := covers_apart (covers_apart center left md) right sep
  rw [← split] at cover
  obtain ⟨i, ii⟩ := six_open_large bad h j dis bigB bigC hc hd bc cd he hf te ef
    um yu.symm ux ua uz
  exact close_six bad h j cover (by simpa using i) (by simpa using ii)

end FoolsSolitaire
