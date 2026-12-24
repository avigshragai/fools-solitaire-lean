module

public import LeanPractice.FoolsSolitaire.Cycle.SixLayout

/-! # Two opening pairs on the deferred six-cycle -/

@[expose] public section

namespace FoolsSolitaire

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A E B C : Finset V} {x y a b z t c d e f u : V}

private theorem advance {H K L : Finset V} {p q r : V}
    (play : Reach G S H K) (pq : G.Adj p q) (qr : G.Adj q r)
    (hp : p ∈ S) (hq : q ∈ S) (occ : p ∉ K ∧ q ∉ K) (hole : r ∈ K)
    (next : L = jump K p q r) : Reach G S H L := by
  have valid := play.wellFormed.2
  exact play.tail ⟨p, q, r, ⟨valid, hp, hq, valid hole, pq.ne, fun eq => occ.1 (eq ▸ hole),
    qr.ne, pq, qr, occ.1, occ.2, hole⟩, next⟩

theorem six_open_small
    (bad : BadP G S x y) (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t})
    (bigB : B ∈ largeParts G (off S b A)) (bigC : C ∈ largeParts G (off S t E))
    (hc : c ∈ B) (hd : d ∈ B) (bc : G.Adj b c) (cd : G.Adj c d)
    (he : e ∈ C) (hf : f ∈ C) (te : G.Adj t e) (ef : G.Adj e f) :
    Reach G S {x} {b,t,z,c,f} ∧ Reach G S {x,y} {b,t,x,c,d,e} := by
  obtain ⟨_, _, _, _, mx, ma, mz, my, _, _, _, _, de, fa, _⟩ := deferred_layout bad h j dis
  have subB := (mem_parts_iff.mp (mem_largeParts.mp bigB).1).2.1
  have subC := (mem_parts_iff.mp (mem_largeParts.mp bigC).1).2.1
  have bE := de (Finset.mem_insert_self _ _)
  have tA := fa (Finset.mem_insert_self _ _)
  have nb : b ∉ A := fun m => (Finset.mem_sdiff.mp ((mem_parts_iff.mp h.part).2.1 m)).2
    (Finset.mem_singleton_self _)
  have nt : t ∉ E := fun m => (Finset.mem_sdiff.mp ((mem_parts_iff.mp j.part).2.1 m)).2
    (Finset.mem_singleton_self _)
  have cE := de (Finset.mem_insert_of_mem (subB hc))
  have dE := de (Finset.mem_insert_of_mem (subB hd))
  have eA := fa (Finset.mem_insert_of_mem (subC he))
  have fA := fa (Finset.mem_insert_of_mem (subC hf))
  have cD := subB hc
  have dD := subB hd
  have eF := subC he
  have fF := subC hf
  simp only [off, Finset.mem_sdiff, Finset.mem_singleton] at cD dD eF fF
  have := cd.ne
  have := ef.ne
  have := h.xa.ne
  have := j.xa.ne
  have := h.yx
  have := h.ya
  have := j.ya
  have az : a ≠ z := fun eq => Finset.disjoint_left.mp dis
    (by simp : a ∈ ({a,b} : Finset V)) (by simp [eq])
  clear de fa subB subC
  simp only [Finset.mem_inter] at mx ma mz my
  constructor
  · have p0 : Reach G S {x} {x} :=
      .refl (Finset.singleton_subset_iff.mpr h.hx)
    have p1 : Reach G S {x} {t,z} :=
      advance p0 j.ab.symm j.xa.symm j.hb j.ha
        (by simp only [Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p2 : Reach G S {x} {f,e,z} :=
      advance p1 ef.symm te.symm fF.1.1 eF.1.1
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p3 : Reach G S {x} {y,t,f,z} :=
      advance p2 j.byAdj.symm te h.hy j.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    exact
      advance p3 bc.symm h.byAdj cD.1.1 h.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
  · have p0 : Reach G S {x,y} {x,y} :=
      .refl (Finset.insert_subset h.hx (Finset.singleton_subset_iff.mpr h.hy))
    have p1 : Reach G S {x,y} {a,b,x} :=
      advance p0 h.ab h.byAdj h.ha h.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p2 : Reach G S {x,y} {d,c,a,x} :=
      advance p1 cd.symm bc.symm dD.1.1 cD.1.1
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p3 : Reach G S {x,y} {y,b,d,c,x} :=
      advance p2 h.byAdj.symm h.ab.symm h.hy h.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    exact
      advance p3 te.symm j.byAdj eF.1.1 j.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)

theorem six_open_large
    (bad : BadP G S x y) (h : Deferred G S x y a b A) (j : Deferred G S x y z t E)
    (dis : Disjoint ({a,b} : Finset V) {z,t})
    (bigB : B ∈ largeParts G (off S b A)) (bigC : C ∈ largeParts G (off S t E))
    (hc : c ∈ B) (hd : d ∈ B) (bc : G.Adj b c) (cd : G.Adj c d)
    (he : e ∈ C) (hf : f ∈ C) (te : G.Adj t e) (ef : G.Adj e f)
    (hu : u ∈ A ∩ E) (uy : G.Adj u y) (ux : u ≠ x) (ua : u ≠ a) (uz : u ≠ z) :
    Reach G S {x} {b,t,a,z,u,c,f} ∧ Reach G S {x,y} {b,t,a,y,d,e} := by
  obtain ⟨_, _, _, _, mx, ma, mz, my, _, _, _, _, de, fa, _⟩ := deferred_layout bad h j dis
  have subB := (mem_parts_iff.mp (mem_largeParts.mp bigB).1).2.1
  have subC := (mem_parts_iff.mp (mem_largeParts.mp bigC).1).2.1
  have bE := de (Finset.mem_insert_self _ _)
  have tA := fa (Finset.mem_insert_self _ _)
  have nb : b ∉ A := fun m => (Finset.mem_sdiff.mp ((mem_parts_iff.mp h.part).2.1 m)).2
    (Finset.mem_singleton_self _)
  have nt : t ∉ E := fun m => (Finset.mem_sdiff.mp ((mem_parts_iff.mp j.part).2.1 m)).2
    (Finset.mem_singleton_self _)
  have cE := de (Finset.mem_insert_of_mem (subB hc))
  have dE := de (Finset.mem_insert_of_mem (subB hd))
  have eA := fa (Finset.mem_insert_of_mem (subC he))
  have fA := fa (Finset.mem_insert_of_mem (subC hf))
  have cD := subB hc
  have dD := subB hd
  have eF := subC he
  have fF := subC hf
  simp only [off, Finset.mem_sdiff, Finset.mem_singleton] at cD dD eF fF
  have := cd.ne
  have := ef.ne
  have := h.xa.ne
  have := j.xa.ne
  have := h.yx
  have := h.ya
  have := j.ya
  have az : a ≠ z := fun eq => Finset.disjoint_left.mp dis
    (by simp : a ∈ ({a,b} : Finset V)) (by simp [eq])
  have fresh : u ∉ ({x,a,b,y,t,z} : Finset V) := by
    have := uy.ne
    simp only [Finset.mem_inter] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun m => by rcases m with m | m | m | m | m | m <;> grind only
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at fresh
  have us := (Finset.mem_sdiff.mp ((mem_parts_iff.mp h.part).2.1 (Finset.mem_inter.mp hu).1)).1
  clear de fa subB subC
  simp only [Finset.mem_inter] at mx ma mz my hu
  constructor
  · have p0 : Reach G S {x} {x} :=
      .refl (Finset.singleton_subset_iff.mpr h.hx)
    have p1 : Reach G S {x} {b,a} :=
      advance p0 h.ab.symm h.xa.symm h.hb h.ha
        (by simp only [Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p2 : Reach G S {x} {u,y,a} :=
      advance p1 uy h.byAdj.symm us h.hy
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p3 : Reach G S {x} {z,t,u,a} :=
      advance p2 j.ab j.byAdj j.ha j.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p4 : Reach G S {x} {f,e,z,u,a} :=
      advance p3 ef.symm te.symm fF.1.1 eF.1.1
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p5 : Reach G S {x} {y,t,f,z,u,a} :=
      advance p4 j.byAdj.symm te h.hy j.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    exact
      advance p5 bc.symm h.byAdj cD.1.1 h.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
  · have p0 : Reach G S {x,y} {x,y} :=
      .refl (Finset.insert_subset h.hx (Finset.singleton_subset_iff.mpr h.hy))
    have p1 : Reach G S {x,y} {b,a,y} :=
      advance p0 h.ab.symm h.xa.symm h.hb h.ha
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p2 : Reach G S {x,y} {d,c,a,y} :=
      advance p1 cd.symm bc.symm dD.1.1 cD.1.1
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    have p3 : Reach G S {x,y} {e,t,d,c,a} :=
      advance p2 te.symm j.byAdj eF.1.1 j.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)
    exact
      advance p3 h.byAdj.symm bc h.hy h.hb
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; grind only) (by simp)
        (by ext v
            simp only [jump, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            grind only)

end FoolsSolitaire
