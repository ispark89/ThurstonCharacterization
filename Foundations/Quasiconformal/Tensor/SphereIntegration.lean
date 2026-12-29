/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SphereBase
public import Foundations.Quasiconformal.Tensor.SurfaceAnalytic
public import Foundations.Quasiconformal.Beltrami.BeltramiQuotient

@[expose] public section
open Surface Surface.FiniteType
/-! # From the affine Ahlfors–Bers equation to the tensor projection on the sphere -/

open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere OnePoint ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami SphereQuadratic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] (A : SphereMarking S)

variable [CompactSpace S] (F : ThurstonMap S)

omit [CompactSpace S] in
/-- The coefficient of an arbitrary normalized solution, expressed as
a tensor, determines its marked class by the change of coordinate theorem. -/
private theorem class_of_solution (b : Disk) {ν : Ball Y}
    (s : Solves ν (solution b).val) :
    Surface.Beltrami.projection F A b = projection (sphereIntegration A) F.P ν := by
  let c := affineDisk ν
  have sc : Solves ν (solution c).val := solves_of_affine (solves _)
  let e := (solution b).val.symm.trans (solution c).val
  apply (TeichmullerSpace.mk_eq_mk (M := (deform A b).property.marked F.P)
    (N := (deform A c).property.marked F.P)).mpr
  have e₁ := transition sc s
  have e₂ := transition s sc
  refine ⟨e,e₁,e₂,?_⟩
  change SurfaceIsotopicRel ((deform A b).val.trans e).toContinuousMap
    (deform A c).val.toContinuousMap F.P
  have eq : (deform A b).val.trans e = (deform A c).val := by
    ext1 x
    change (solution c).val ((solution b).val.symm ((solution b).val (A.val x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [eq]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => (deform A c).val.isHomeomorph⟩

/-- Lift the inverse of each ordinary label chart in the compatible
tensor ball, starting with its affine Beltrami lift. -/
private theorem chart_tensor (y : TeichmullerSpace S F.P) :
    letI := teichMetric F
    letI := teichAtlas F
    let c := chartAt (LabelSpace F) y
    ∃ m : LabelSpace F → Ball Y, Family (c y) m ∧
      c.symm =ᶠ[𝓝 (c y)] projection (sphereIntegration A) F.P ∘ m := by
  let := teichMetric F
  let := teichAtlas F
  let c := chartAt (LabelSpace F) y
  obtain ⟨b,hb,eq⟩ := Surface.Beltrami.chart_lift F A y
  obtain ⟨L,hl,bnd,e⟩ := affine_extension
  let m (z : LabelSpace F) : Ball Y :=
    ⟨L (b z).val,hl _,(bnd _).trans_lt (mem_ball_zero_iff.mp (b z).property)⟩
  refine ⟨m,hb.mono fun z hz => L.differentiableAt.comp z hz,eq.trans ?_⟩
  filter_upwards with z
  apply class_of_solution A F (b z)
  apply solves_of_affine
  rw [show affineDisk (m z) = b z from Subtype.ext (e _)]
  exact solves _

end Quasiconformal.Tensor
end
