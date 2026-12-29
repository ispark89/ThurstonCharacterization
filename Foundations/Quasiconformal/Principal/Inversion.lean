/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.PrincipalUniqueness
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Foundations.Quasiconformal.Weyl.SobolevCore
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

def centered (f : ℂ ≃ₜ ℂ) := f.trans (Homeomorph.subRight (f 0))
@[simp] theorem centered_zero (f : ℂ ≃ₜ ℂ) : centered f 0 = 0 := sub_self _

theorem center_ne (f : ℂ ≃ₜ ℂ) {z : ℂ} (nz : z ≠ 0) : centered f z ≠ 0 :=
  (centered_zero f) ▸ (centered f).injective.ne nz

theorem inversion_cont (g : ℂ ≃ₜ ℂ) (e : g 0 = 0) :
    Continuous (fun z : ℂ => (g z⁻¹)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds]
    simp only [inv_zero,e]
    have t : Tendsto g (cobounded ℂ) (cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact g.toCocompactMap.cocompact_tendsto'
    exact tendsto_inv₀_cobounded.comp (t.comp tendsto_inv₀_nhdsNE_zero)
  exact (g.continuous.continuousAt.comp (continuousAt_id.inv₀ h)).inv₀
    (fun b => inv_ne_zero h (g.injective (b.trans e.symm)))

def inverted (g : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (centered g z⁻¹)⁻¹
  invFun z := ((centered g).symm z⁻¹)⁻¹
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := inversion_cont _ (centered_zero g)
  continuous_invFun := inversion_cont _ ((centered g).symm_apply_eq.mpr (centered_zero g).symm)

@[simp] theorem inverted_zero (g : ℂ ≃ₜ ℂ) : inverted g 0 = 0 := by
  change (centered g (0:ℂ)⁻¹)⁻¹ = 0
  simp

theorem hol_off {f : ℂ → ℂ} (ad : Admissible univ f) {D : Set ℂ} (op : IsOpen D)
    (eq : ∀ᵐ z : ℂ, z ∈ D → dbar (fderiv ℝ f z) = 0) : DifferentiableOn ℂ f D := by
  have a : Admissible D f :=
    ⟨ad.1.mono (subset_univ _),ad.2.1.mono fun _ h _ => h trivial,
      fun s c _ => ad.2.2 s c (subset_univ _)⟩
  apply (a.sobolev op).holomorphic op a.1
  filter_upwards [eq] with z h hz
  exact (div_eq_zero_iff.mp (h hz)).resolve_right (by norm_num)

theorem analytic_inverted_zero {g : ℂ ≃ₜ ℂ}
    (h : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ g z) :
    AnalyticAt ℂ (inverted g) 0 := by
  have a : ∀ᶠ z : ℂ in 𝓝[≠] 0, DifferentiableAt ℂ (inverted g) z := by
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually h,self_mem_nhdsWithin] with z d nz
    have b : z ≠ 0 := nz
    have dc : DifferentiableAt ℂ (centered g) z⁻¹ := d.sub_const _
    exact (dc.comp z (differentiableAt_id.inv b)).inv (center_ne g (inv_ne_zero b))
  obtain ⟨V,sub,o,m⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp a)
  apply DifferentiableOn.analyticAt _ (o.mem_nhds m)
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (o.mem_nhds m)).mp
  exact ⟨fun z hz => (sub hz.1 hz.2).differentiableWithinAt,(inverted g).continuous.continuousAt⟩

end Quasiconformal.AhlforsBers
end
