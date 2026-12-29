/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.AnalyticQC
public import Foundations.Quasiconformal.Rings.PlaneCylinder

@[expose] public section
open Quasiconformal.Rings
open Set
open scoped Manifold ContDiff
noncomputable section
namespace Surface
/-- The analytic condition implies the two-sided geometric distortion
bound with the SAME K. Use normalized MRMT to straighten each planar
annular model, then transfer its modulus by holomorphic embedding. -/
theorem _root_.Quasiconformal.analytic_qc_implies_geometric {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {K : ℝ} {g : X ≃ₜ Z} (h : Surface.FiniteType.AnalyticQC K g) : Surface.FiniteType.RingQC K g := by
  refine ⟨h.1,?_⟩
  intro A
  obtain ⟨B,p,op,_,mb,hp,jp,im⟩ := Quasiconformal.Rings.plane_model A 0
  have conn : IsPreconnected B.region := by
    have cv : Convex ℝ (strip B.h) := by
      rw [show strip B.h = Complex.imLm ⁻¹' Ioo (-(B.h / 2)) (B.h / 2) from
        Set.ext fun z => show |z.im| < B.h / 2 ↔ -(B.h / 2) < z.im ∧ z.im < B.h / 2 from abs_lt]
      exact (convex_Ioo _ _).linear_preimage _
    exact cv.isPreconnected.image B.g B.hol.continuousOn
  obtain ⟨e,qe,he⟩ := Weyl.analytic_stoilow_factorization g h op conn p hp
  obtain ⟨C,rc,lo,hi⟩ := qe.2 B
  have ji : InjOn (g ∘ p ∘ e.symm) (e '' B.region) :=
    g.injective.comp_injOn (jp.comp e.symm.injective.injOn (by
      rintro _ ⟨z,hz,rfl⟩
      rwa [Homeomorph.symm_apply_apply]))
  obtain ⟨D,rd,md⟩ := Quasiconformal.Rings.patch_cylinder he ji C rc.subset
  refine ⟨D,?_,?_,?_⟩
  · rw [rd,rc,image_image,← im,image_image]
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
  · rw [md,← mb]
    exact lo
  · rw [md,← mb]
    exact hi

theorem _root_.Quasiconformal.quasiconformal_analytic_iff_geometric {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (K : ℝ) (g : X ≃ₜ Z) : Surface.FiniteType.AnalyticQC K g ↔ Surface.FiniteType.RingQC K g :=
  ⟨Quasiconformal.analytic_qc_implies_geometric, Quasiconformal.geometric_qc_implies_analytic K g⟩

end Surface
end
