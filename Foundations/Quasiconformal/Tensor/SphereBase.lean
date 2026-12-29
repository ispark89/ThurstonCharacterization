/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.BeltramiEquation
public import Foundations.Quasiconformal.Tensor.AffineTensor
public import Foundations.Quasiconformal.Tensor.SurfaceProjectionCore

@[expose] public section
open Surface Surface.FiniteType
/-! # From the affine Ahlfors–Bers equation to the tensor projection on the sphere -/

open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere OnePoint ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami SphereQuadratic

/-- The Wirtinger chain rule for a complex change of source and target. -/
theorem change_coordinates (L : ℂ →L[ℝ] ℂ) (a b μ : ℂ) (an : a ≠ 0)
    (eq : dbar L = μ * dz L) :
    dbar ((scale b).comp (L.comp (scale a))) =
      μ * conj a / a * dz ((scale b).comp (L.comp (scale a))) := by
  have pre : dz (L.comp (scale a)) = dz L * a ∧
      dbar (L.comp (scale a)) = dbar L * conj a := by
    let R (x : Y) := ((south x * a : ℂ) : Y)
    have d : localDeriv R ((0 : ℂ) : Y) = a := by
      simp only [localDeriv,R,chart_coe,south_symm,south_coe]
      simp
    have e := wirtinger_comp L R 0
    rw [AreaFormula.jac,d] at e
    exact e
  have post (M : ℂ →L[ℝ] ℂ) : dz ((scale b).comp M) = dz M * b ∧
      dbar ((scale b).comp M) = dbar M * b := by
    have app (x : ℂ) : ((scale b).comp M) x = M x * b := rfl
    simp only [dz,dbar,app]
    constructor <;> ring
  rw [(post _).1,(post _).2,pre.1,pre.2,eq]
  field_simp

def affineDisk (μ : Ball Y) : Disk :=
  ⟨μ.val (localParam ((0 : ℂ) : Y)), mem_ball_zero_iff.mpr (local_norm _ _)⟩

/-- Solving the affine equation suffices in every finite holomorphic
parameter and target chart, including the chart at infinity. -/
theorem solves_of_affine {μ : Ball Y} {u : Y ≃ₜ Y}
    (hu : Surface.Beltrami.Solves (affineDisk μ).val u) : Solves μ u := by
  refine ⟨hu.1.imp fun _ h => h.toFT,?_⟩
  intro p y
  let d := chartAt ℂ y
  let h := south ∘ p.f
  let D := p.U ∩ (p.f ⁻¹' south.source)
  let q := localParam ((0 : ℂ) : Y)
  have op : IsOpen D := by
    rw [show D = p.U ∩ (p.f ⁻¹' south.source) from rfl,south_source,preimage_compl,
      ← Set.sdiff_eq]
    rw [show p.U \ p.f ⁻¹' {OnePoint.infty} = p.U \ (p.U ∩ p.f ⁻¹' {OnePoint.infty}) by ext; simp]
    exact p.op.sdiff (p.fin ∞).isClosed
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  have dh : DifferentiableOn ℂ h D := by
    intro z hz
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((ds.mdifferentiableAt hz.2).comp z (p.hol.mdifferentiableAt (p.op.mem_nhds hz.1)))).differentiableWithinAt
  have e (z : ℂ) (hz : z ∈ D) : p.f z = ((h z : ℂ) : Y) := (south.left_inv hz.2).symm
  have fin (x : ℂ) : (D ∩ h ⁻¹' {x}).Finite := by
    apply (p.fin (x : Y)).subset
    rintro z ⟨zd,hz⟩
    exact ⟨zd.1,(e z zd).trans (congrArg OnePoint.some (show h z = x from hz))⟩
  have mh : MapsTo h D q.U := by
    simp only [q,localParam,chart_coe]
    exact fun _ hz => south.map_source hz.2
  have eq : EqOn p.f (q.f ∘ h) D := by
    simp only [q,localParam,chart_coe]
    exact fun z hz => e z hz
  have ten := μ.property.1.2 p q D op inter_subset_left h dh mh eq
  have aeD : ∀ᵐ z : ℂ, z ∈ p.U → z ∈ D := by
    filter_upwards [compl_mem_ae_iff.mpr ((p.fin ∞).measure_zero volume)] with z hz zu
    exact ⟨zu,by rw [south_source]; exact fun ne => hz ⟨zu,ne⟩⟩
  have off : ∀ᵐ z : ℂ, z ∈ p.U → u (p.f z) ∈ south.source := by
    filter_upwards [compl_mem_ae_iff.mpr ((p.fin (u.symm ∞)).measure_zero volume)] with z hz zu
    rw [south_source]
    exact fun ne => hz ⟨zu,u.eq_symm_apply.mpr ne⟩
  filter_upwards [aeD,off,regular_ae op dh fin,ten,
    ae_preimage_on_regular h (ae_iff.mp hu.2)] with z ed ok reg co good zu zy
  have zd := ed zu
  have dn := reg zd
  have dif := (dh.analyticAt (op.mem_nhds zd)).hasStrictDerivAt
  have sol := not_not.mp (good ⟨_,dif,dn⟩)
  let b := d ∘ south.symm
  have sz : u (p.f z) ∈ south.source := ok zu
  have ez : affine u (h z) = south (u (p.f z)) := by rw [e z zd]; rfl
  have db : DifferentiableAt ℂ b (affine u (h z)) := by
    rw [ez]
    apply mdifferentiableAt_iff_differentiableAt.mp
    apply MDifferentiableAt.comp (I' := 𝓘(ℂ))
    · exact (mdifferentiable_chart (I := 𝓘(ℂ)) y).mdifferentiableAt (by rwa [south.left_inv sz])
    · exact ds.mdifferentiableAt_symm (south.map_source sz)
  have localEq : d ∘ u ∘ p.f =ᶠ[𝓝 z] b ∘ affine u ∘ h := by
    have cont := u.continuous.continuousAt.comp (p.hol.mdifferentiableAt (p.op.mem_nhds zu)).continuousAt
    filter_upwards [op.eventually_mem zd, cont.eventually (south.open_source.eventually_mem sz)] with w wd ws
    change d (u (p.f w)) = d (south.symm (south (u (h w : Y))))
    change u (p.f w) ∈ south.source at ws
    rw [← e w wd,south.left_inv ws]
  have d1 : HasFDerivAt h (scale (deriv h z)) z := dif.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have d2 : HasFDerivAt b (scale (deriv b (affine u (h z)))) (affine u (h z)) :=
    db.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have tot := (d2.comp (f := affine u ∘ h) z (sol.1.hasFDerivAt.comp z d1)).congr_of_eventuallyEq localEq
  refine ⟨tot.differentiableAt,?_⟩
  rw [tot.fderiv,co zd]
  exact change_coordinates _ _ _ _ dn sol.2

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] (A : SphereMarking S)

/-- Ahlfors–Bers provides genuine solutions on the sphere for the general
tensor model, with all finite parameters included in the equation. -/
def sphereIntegration : Integration (A.property.marked ∅) where
  deform μ := (deform A (affineDisk μ)).property.marked ∅
  solves μ := by
    change Ball Y at μ
    change Solves (X := Y) (Z := Y) μ (A.val.symm.trans (deform A (affineDisk μ)).val)
    have e : A.val.symm.trans (deform A (affineDisk μ)).val = (solution (affineDisk μ)).val := by
      ext1 x
      change (solution (affineDisk μ)).val (A.val (A.val.symm x)) = _
      rw [Homeomorph.apply_symm_apply]
    rw [e]
    exact solves_of_affine (solves _)

end Quasiconformal.Tensor
end
