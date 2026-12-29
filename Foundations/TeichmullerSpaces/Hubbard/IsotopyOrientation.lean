/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.GenusZero
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section
/-! # Orientation of continuous isotopies

These are the original orientation lemmas from Hubbard/Conformal;
they are isolated so their topological proof is usable independently
of the rigidity theorem. -/
open Surface Surface.FiniteType Thurston Set Filter Topology Function
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard
section
variable {S X : Type} [TopologicalSpace S] [T1Space S]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The orientation of a germ of local coordinates is invariant along a
continuous family of injective maps into a Riemann surface. -/
theorem sameOrientation_along_injections (H : C(unitInterval × S,X))
    (inj : ∀ t, Injective fun y => H (t,y)) (x : S) (t s : unitInterval) :
    SameOrientation x (fun y => chartAt ℂ (H (t,x)) (H (t,y)))
      (fun y => chartAt ℂ (H (s,x)) (H (s,y))) := by
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let F (t : unitInterval) (y : S) := chartAt ℂ (H (t,x)) (H (t,y))
  refine isPreconnected_univ.induction₂' (fun t s => SameOrientation x (F t) (F s))
    ?_ (fun _ _ _ _ _ _ a b => a.trans b) (mem_univ t) (mem_univ s)
  intro t _
  let c := chartAt ℂ (H (t,x))
  have ax : H (t,x) ∈ c.source := mem_chart_source _ _
  obtain ⟨A,ha,V,hv,sub⟩ := mem_nhds_prod_iff.mp
    (H.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds ax))
  obtain ⟨U,uv,ou,xu⟩ := mem_nhds_iff.mp hv
  obtain ⟨B,⟨ob,tb,pb⟩,ba⟩ := (isOpen_isPathConnected_basis t).mem_iff.mp ha
  filter_upwards [nhdsWithin_le_nhds (ob.mem_nhds tb)] with s sb
  obtain ⟨γ,hγ⟩ := pb.joinedIn _ tb _ sb
  have src (u : unitInterval) (y : S) (hy : y ∈ U) : H (γ u,y) ∈ c.source :=
    sub ⟨ba (hγ u),uv hy⟩
  let D := U \ {x}
  let L : C(unitInterval × ↥D,ℂ) := ⟨fun z =>
      c (H (γ z.1,z.2.val)) - c (H (γ z.1,x)),
    (c.continuousOn.comp_continuous (H.continuous.comp
      ((γ.continuous.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)))
      (fun z => src z.1 z.2.val z.2.property.1)).sub
    (c.continuousOn.comp_continuous (H.continuous.comp
      ((γ.continuous.comp continuous_fst).prodMk continuous_const))
      (fun z => src z.1 x xu))⟩
  have same : SameOrientation x (F t) (fun y => c (H (s,y))) := by
    refine SameOrientation.of_homotopy ou xu L ?_ ?_ ?_
    · intro u y
      exact sub_ne_zero.mpr (fun e => y.property.2
        (inj (γ u) (c.injOn (src u y.val y.property.1) (src u x xu) e)))
    · intro y
      change c (H (γ 0,y.val)) - c (H (γ 0,x)) = _
      rw [γ.source]
    · intro y
      change c (H (γ 1,y.val)) - c (H (γ 1,x)) = _
      rw [γ.target]
  have sx : H (s,x) ∈ c.source := sub ⟨ba sb,uv xu⟩
  have change := SphereUniformization.sameOrientation (chart_mem_atlas ℂ (H (t,x)))
    (chart_mem_atlas ℂ (H (s,x))) _ sx (mem_chart_source _ _)
  have cs : Continuous (fun y => H (s,y)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id')
  have eq : SameOrientation x (F t) (F s) := same.trans
    (change.precomp (f := fun y => H (s,y)) rfl (Eventually.of_forall fun _ => cs.continuousAt)
      (by filter_upwards [self_mem_nhdsWithin] with y hy using fun e => hy (inj s e)))
  exact ⟨eq,eq.symm⟩

/-- An isotopy to a positive marking gives a positive marking, even if
the isotopy is only continuous and no smoothness is assumed. -/
theorem orientation_of_isotopic [ChartedSpace Plane S] {P : Set S} {a b : S ≃ₜ X}
    (iso : SurfaceIsotopicRel a.toContinuousMap b.toContinuousMap P)
    (pos : IsOrientationPreservingMarking b) : IsOrientationPreservingMarking a := by
  obtain ⟨H,h⟩ := iso
  apply (marking_iff _).mpr
  intro d hd
  apply (orientedChart_iff _).mpr
  intro k hk x hx dx
  have same := sameOrientation_along_injections H.toHomotopy.toContinuousMap
    (fun t => (h t).injective) x 0 1
  have ab : SameOrientation x (fun y => chartAt ℂ (a x) (a y))
      (fun y => chartAt ℂ (b x) (b y)) := by
    refine same.congr (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · exact congrArg₂ (fun z w => chartAt ℂ z w) (H.apply_zero x) (H.apply_zero y)
    · exact congrArg₂ (fun z w => chartAt ℂ z w) (H.apply_one x) (H.apply_one y)
  have sel := (marking_iff _).mp pos _ (chart_mem_atlas ℂ (b x))
  have hb := (orientedChart_iff _).mp sel k hk x hx ⟨trivial,mem_chart_source _ _⟩
  have ca := SphereUniformization.sameOrientation (chart_mem_atlas ℂ (a x))
    hd (a x) (mem_chart_source _ _) dx.2
  exact (hb.trans ab.symm).trans (ca.chart a.toOpenPartialHomeomorph trivial rfl)

end

end Teichmuller.Hubbard
end
