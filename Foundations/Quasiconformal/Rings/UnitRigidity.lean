/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.SharpPlanar

@[expose] public section
open Surface Surface.FiniteType
/-! # Rigidity at unit ring distortion -/
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.Rings
open Surface.Beltrami Weyl

theorem RingOn.unit_dbar {D : Set ℂ} {f : ℂ → ℂ} (q : RingOn 1 D f)
    (op : IsOpen D) (c : ContinuousOn f D) (i : InjOn f D)
    (x : ℂ) (hx : x ∈ D) (d : DifferentiableAt ℝ f x)
    (j : 0 ≤ jac (fderiv ℝ f x)) : dbar (fderiv ℝ f x) = 0 := by
  simpa using q.sharp_ratio op c i x hx d j

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

private theorem unit_local (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (u : X ≃ₜ Z) (orient : IsOrientationPreservingMarking (b.trans u))
    (q : RingQC 1 u) (x : X) : LocalEq u x (fun _ => 0) := by
  obtain ⟨k,_,lt,bd⟩ := Quasiconformal.Tensor.preferred_bounds b pos u orient q
  let a := chartAt ℂ x
  let d := chartAt ℂ (u x)
  let D := a.target ∩ (u ∘ a.symm) ⁻¹' d.source
  have op : IsOpen D := (u.continuous.comp_continuousOn a.symm.continuousOn).isOpen_inter_preimage
    a.open_target d.open_source
  have da : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a.symm a.target := (Quasiconformal.Tensor.localParam x).hol
  obtain ⟨r,c,i⟩ := q.patch (da.mono (show D ⊆ a.target from inter_subset_left))
    (a.symm.injOn.mono inter_subset_left) (u x) (fun _ h => h.2)
  filter_upwards [bd x (u x)] with z hz ha hb
  obtain ⟨df,le⟩ := hz ha hb
  refine ⟨df,?_⟩
  rw [zero_mul]
  apply r.unit_dbar op c i z ⟨ha,hb⟩ df
  rw [jac_eq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
    (le.trans (mul_le_of_le_one_left (norm_nonneg _) lt.le)) 2)

/-- Any orientation-preserving unit-ring homeomorphism is biholomorphic. -/
theorem _root_.Surface.FiniteType.RingQC.biholomorphic_one (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (u : X ≃ₜ Z) (orient : IsOrientationPreservingMarking (b.trans u))
    (q : RingQC 1 u) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u.symm := by
  have a := unit_local b pos u orient q
  have e := unit_local b pos (Homeomorph.refl X) pos (RingQC.refl X)
  have t : ∀ᵐ z : ℂ, ‖(0:ℂ)‖ < 1 := Eventually.of_forall fun _ => by simp
  exact ⟨External.qc_weyl ⟨1,q⟩ ⟨1,RingQC.refl X⟩ (R := id) mdifferentiable_id
      (fun y => finite_singleton y) (Eventually.of_forall fun x => ⟨_,t,a x,e x⟩),
    External.qc_weyl ⟨1,RingQC.refl X⟩ ⟨1,q⟩ (R := id) mdifferentiable_id
      (fun y => finite_singleton y) (Eventually.of_forall fun x => ⟨_,t,e x,a x⟩)⟩

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

theorem _root_.Surface.FiniteType.RepresentsQC.rigid (q : RepresentsQC M N 1) : TeichEquivalent M N := by
  let := M.topology
  let := M.charted
  let := M.hausdorff
  let := M.analytic
  let := N.topology
  let := N.charted
  let := N.hausdorff
  let := N.analytic
  obtain ⟨u,h,o,i⟩ := q
  obtain ⟨a,b⟩ := h.biholomorphic_one M.f M.orientation u o
  exact ⟨u,a,b,i⟩

end Quasiconformal.Rings
end
