/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Universal
public import Foundations.RiemannSurfaces.Perron.BorderedDisk
@[expose] public section
open Topology TopologicalSpace Filter Set Metric Complex Surface Surface.Collar Surface.Collar.Polar
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

lemma cay_mem {z : ℂ} (h : z ∈ halfPlane) : cay I z ∈ ball (0:ℂ) 1 := by
  have a := cay_disk (a := I) (by simp) h
  rw [normSq_eq_norm_sq] at a
  exact mem_ball_zero_iff.mpr (by nlinarith)

lemma disk_sq {z : ℂ} (h : z ∈ ball (0:ℂ) 1) : normSq z < 1 := by
  rw [normSq_eq_norm_sq]
  nlinarith [mem_ball_zero_iff.mp h,norm_nonneg z]

lemma cay_diff_at {z : ℂ} (h : z ∈ halfPlane) : DifferentiableAt ℂ (cay I) z :=
  (differentiableAt_id.sub_const I).div (differentiableAt_id.sub_const _) (away_conj (by simp) h)

def cayleyDisk : ↥halfPlane ≃ₜ DiskSpace where
  toFun z := ⟨_,cay_mem z.property⟩
  invFun w := ⟨_,uncay_upper (a := I) (by simp) (disk_sq w.property)⟩
  left_inv z := Subtype.ext (uncay_cay (by simp) z.property)
  right_inv w := Subtype.ext (cay_uncay (by simp) (disk_sq w.property))
  continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.mpr
    fun z => (cay_diff_at z.property).continuousAt.comp continuous_subtypeVal.continuousAt) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.sub (continuous_subtypeVal.mul continuous_const)).div
      (continuous_const.sub continuous_subtypeVal) (fun w => disk_denom (disk_sq w.property))) _

variable {Y X : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {p : Y → X}

lemma plane_hol (f : Y ≃ₜ ℂ)
    (inv : ∀ j ∈ atlas ℂ Y, ∀ z, f.symm z ∈ j.source → AnalyticAt ℂ (j ∘ f.symm) z) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.symm := by
  intro z
  exact (Thurston.inCharts (f := f.symm) (mem_chart_source ℂ z)
    (mem_chart_source ℂ (f.symm z))).mpr ⟨f.symm.continuous.continuousAt,
      (inv _ (chart_mem_atlas ℂ _) z (mem_chart_source _ _)).differentiableAt⟩

omit [IsManifold 𝓘(ℂ) ω X] in
lemma disk_cover (cov : IsCoveringMap p) (sur : Function.Surjective p)
    (dp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (f : Y ≃ₜ DiskSpace)
    (inv : ∀ j ∈ atlas ℂ Y, ∀ z ∈ ball (0:ℂ) 1, back f z ∈ j.source →
      AnalyticAt ℂ (j ∘ back f) z) : Nonempty (Cover X) := by
  let g := back f ∘ cay I
  have d : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g halfPlane := by
    intro z hz
    have b := cay_mem hz
    apply MDifferentiableAt.mdifferentiableWithinAt
    refine (Thurston.inCharts (f := g) (mem_chart_source ℂ z)
      (mem_chart_source ℂ (g z))).mpr ⟨(back_cont f b).comp (cay_diff_at hz).continuousAt,?_⟩
    exact (inv _ (chart_mem_atlas ℂ (g z)) _ b (mem_chart_source _ _)).differentiableAt.comp z
      (cay_diff_at hz)
  let H := cayleyDisk.trans f.symm
  have e : (fun z : ↥halfPlane => p (g z)) = p ∘ H := by
    funext z
    change p (back f (cay I z)) = _
    rw [back,dite_eq_left (cay_mem z.property)]
    rfl
  refine ⟨⟨p ∘ g,?_,?_,dp.comp_mdifferentiableOn d⟩⟩
  · exact e.symm ▸ cov.comp_homeomorph H
  intro x
  obtain ⟨w,hw⟩ := (sur.comp H.surjective) x
  exact ⟨w.val,w.property,(congrFun e w).trans hw⟩

end Uniformization.Perron
