/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPlanarCollar

@[expose] public section
open Surface.Annulus
/-! # Lifting a bicollar

The entire open annulus retracts to its central circle via radial
contraction. Reverse the homotopy and lift it starting from the given
copy of that circle. Injectivity follows from injectivity downstairs.
-/
open Set Function Topology
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [T2Space X] {p : E → X}

theorem lift_compact_bicollar (cov : IsCoveringMap p) {A : Set E}
    (compact : IsCompact A) (inj : InjOn p A) (b : Bicollar (p '' A)) :
    Bicollar A := by
  obtain ⟨F,iF,core⟩ := b
  have : CompactSpace A := isCompact_iff_compactSpace.mp compact
  have emb : IsEmbedding (A.domRestrict p) :=
    ((cov.continuous.comp continuous_subtypeVal).isClosedEmbedding inj.injective).isEmbedding
  have mem (z : Circle) : F (z,0) ∈ range (A.domRestrict p) := by
    rw [range_domRestrict,← core]
    exact mem_range_self z
  let j : Circle → A := fun z => emb.toHomeomorph.symm ⟨F (z,0),mem z⟩
  have cj : Continuous j :=
    emb.toHomeomorph.symm.continuous.comp
      ((F.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  have pj (z : Circle) : p (j z).val = F (z,0) :=
    congrArg Subtype.val (emb.toHomeomorph.apply_symm_apply ⟨F (z,0),mem z⟩)
  let J : C(Circle × ℝ,E) :=
    ⟨fun w => (j w.1).val, continuous_subtypeVal.comp (cj.comp continuous_fst)⟩
  let H : C(I × (Circle × ℝ),X) :=
    ⟨fun y => F (y.2.1,y.1.val*y.2.2),
      F.continuous.comp (continuous_snd.fst.prodMk
        ((continuous_subtypeVal.comp continuous_fst).mul continuous_snd.snd))⟩
  have init (w : Circle × ℝ) : H (0,w) = p (J w) := by
    change F (w.1,(0 : ℝ)*w.2) = p (j w.1).val
    rw [zero_mul,pj]
  let K := cov.liftHomotopy H J init
  have proj (t : I) (w : Circle × ℝ) : p (K (t,w)) = F (w.1,t.val*w.2) :=
    congrFun (cov.liftHomotopy_lifts H J init) (t,w)
  let L : C(Circle × ℝ,E) := ⟨fun w => K (1,w),
    K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have pl (w : Circle × ℝ) : p (L w) = F w := by
    change p (K (1,w)) = F w
    rw [proj,show (1 : I).val = 1 from rfl,one_mul]
  have center (z : Circle) : L (z,0) = (j z).val := by
    have eq : (fun t : I => K (t,(z,0))) = fun _ => (j z).val := by
      refine cov.eq_of_comp_eq
        (K.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_
        0 (cov.liftHomotopy_zero H J init (z,0))
      funext t
      change p (K (t,(z,0))) = p (j z).val
      rw [proj,pj,mul_zero]
    exact congrFun eq 1
  refine ⟨L,fun a b e => iF ((pl a).symm.trans ((congrArg p e).trans (pl b))),?_⟩
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    change L (z,0) ∈ A
    rw [center]
    exact (j z).property
  · intro hy
    obtain ⟨z,hz⟩ := (show p y ∈ range (fun z => F (z,0)) by
      rw [core]; exact mem_image_of_mem p hy)
    exact ⟨z,(center z).trans (inj (j z).property hy ((pj z).trans hz))⟩

theorem lift_bicollar (cov : IsCoveringMap p) {v : ℝ → E}
    (hv : Simple v) (inj : InjOn p (range v)) (b : Bicollar (p '' range v)) :
    Bicollar (range v) := by
  apply lift_compact_bicollar cov _ inj b
  have eq : range v = range (fun t : I => v (t:ℝ)) := by
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact covers_I hv.period t
    · rintro _ ⟨t,rfl⟩
      exact mem_range_self _
  rw [eq]
  exact isCompact_range (hv.cont.comp continuous_subtypeVal)

end Surface.Epstein
end
open Surface.Epstein
#print axioms lift_compact_bicollar
#print axioms lift_bicollar
