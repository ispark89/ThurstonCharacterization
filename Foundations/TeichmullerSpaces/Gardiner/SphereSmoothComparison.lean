/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothChain
public import Foundations.TeichmullerSpaces.Gardiner.SphereSmoothing
public import TeichmullerSpace.Automorphism
public import TeichmullerSpace.Compare

@[expose] public section

/-! # The unmarked comparison on the sphere

Uniformize the two compact surfaces so that the images of one common point
are both zero. The resulting change of markings is a positive sphere
homeomorphism fixing zero. Its unmarked isotopy gives a biholomorphic
representative before the finite set of marks is corrected.
-/

open Set Filter Topology Surface Surface.FiniteType Thurston Thurston.Sphere
open scoped Manifold ContDiff Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

private theorem positive_south_zero (h : Y ≃ₜ Y) (pos : Positive h)
    (hz : h ((0 : ℂ) : Y) = ((0 : ℂ) : Y)) :
    SameOrientation ((0 : ℂ) : Y) south (south ∘ h) := by
  let o := ((0 : ℂ) : Y)
  have os : o ∈ south.source := by rw [south_source]; exact OnePoint.coe_ne_infty _
  have hs : OrientedChart south := oriented (show south ∈ atlas ℂ Y from Or.inl rfl)
  have ht : OrientedChart (h.toOpenPartialHomeomorph.trans south) := pos.marking
  have ho : h o ∈ south.source := hz.symm ▸ os
  exact ((orientedChart_iff _).mp hs _ (chart_mem_atlas _ o) o (mem_chart_source _ o) os).symm.trans
    ((orientedChart_iff _).mp ht _ (chart_mem_atlas _ o) o (mem_chart_source _ o) ⟨trivial, ho⟩)

/-- The unmarked smoothing in genus zero can be chosen biholomorphic. -/
theorem unmarked_biholomorphism_sphere (M N : MarkedRiemannSurface S P)
    (sph : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0) :
    ∃ u : M.X ≃ₜ N.X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u.symm ∧
      SurfaceIsotopicRel (M.f.trans u).toContinuousMap N.f.toContinuousMap ∅ := by
  obtain ⟨a, da, ia⟩ := (Surface.External.spherical_uniformization finite_empty
    (M.remark ∅)) ⟨rfl, sph⟩
  obtain ⟨b₀, db₀, ib₀⟩ := (Surface.External.spherical_uniformization finite_empty
    (N.remark ∅)) ⟨rfl, sph⟩
  change M.X ≃ₜ Y at a
  change N.X ≃ₜ Y at b₀
  let f := M.f.trans a
  let o := ((0 : ℂ) : Y)
  obtain ⟨t, dt, et⟩ := send_to_infty (b₀ (N.f (f.symm o)))
  let c := t.trans inversion
  have dc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c := inversion_rational.mdifferentiable.comp dt
  let b := b₀.trans c
  have db : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b := dc.comp db₀
  have ib : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b.symm := ib₀.comp (inverse_holomorphic dc)
  let h := f.symm.trans (N.f.trans b)
  have hz : h o = o := by
    change inversion (t (b₀ (N.f (f.symm o)))) = o
    rw [et]
    rfl
  have hp : Positive h :=
    (Positive.of_marking (positive_of_biholomorph M a da ia)).symm.trans
      (Positive.of_marking (positive_of_biholomorph N b db ib))
  have iso := Surface.Disk.sphere_isotopic_of_sameOrientation h hz (positive_south_zero h hp hz)
  have lifted := (iso.precomposeHomeo f (P := ∅) (by simp)).postcomp b.symm
  have e : b.symm.toContinuousMap.comp (h.toContinuousMap.comp f.toContinuousMap) =
      N.f.toContinuousMap := by
    ext x
    change b.symm (b (N.f (f.symm (f x)))) = N.f x
    rw [f.symm_apply_apply, b.symm_apply_apply]
  rw [e] at lifted
  exact ⟨a.trans b.symm, ib.comp da, ia.comp db, lifted⟩

/-- A smooth representative of the unmarked class for spherical surfaces. -/
theorem unmarked_smoothing_sphere (M N : MarkedRiemannSurface S P)
    (sph : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0) :
    ∃ u : M.X ≃ₜ N.X, PositiveC1 u ∧
      SurfaceIsotopicRel (M.f.trans u).toContinuousMap N.f.toContinuousMap ∅ := by
  obtain ⟨u, du, _, iso⟩ := unmarked_biholomorphism_sphere M N sph
  exact ⟨u, PositiveC1.of_holomorphic du, iso⟩

end Teichmuller.Gardiner
end
