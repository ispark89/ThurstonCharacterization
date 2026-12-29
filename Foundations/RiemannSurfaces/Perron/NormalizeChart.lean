/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.ExciseBarrier
@[expose] public section


open Topology TopologicalSpace Filter Set Metric Complex
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {Z Y : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [TopologicalSpace Y]
  {i : Z → Y}

@[instance_reducible] def expanded (Z : Type*) [TopologicalSpace Z] [ChartedSpace ℂ Z] : ChartedSpace ℂ Z where
  atlas := {l | ∃ k ∈ atlas ℂ Z, ∃ h : ℂ ≃ₜ ℂ, (∀ z, AnalyticAt ℂ h z) ∧
    (∀ z, AnalyticAt ℂ h.symm z) ∧ l = k.transHomeomorph h}
  chartAt := chartAt ℂ
  mem_chart_source := mem_chart_source ℂ
  chart_mem_atlas x := ⟨_,chart_mem_atlas ℂ x,Homeomorph.refl _,fun _ => analyticAt_id,
    fun _ => analyticAt_id,rfl⟩

lemma into_expanded : atlas ℂ Z ⊆ @atlas ℂ _ Z _ (expanded Z) :=
  fun j h => ⟨j,h,Homeomorph.refl _,fun _ => analyticAt_id,fun _ => analyticAt_id,rfl⟩

lemma expanded_exterior (ex : ExteriorCharts i) : @ExteriorCharts Z Y _ (expanded Z) _ i := by
  intro y hy
  obtain ⟨V,φ,b,o,m,c,n,a,d⟩ := ex y hy
  refine ⟨V,φ,b,o,m,c,n,a,?_⟩
  rintro _ ⟨j,hj,g,_,t,rfl⟩ w hw
  have l : AnalyticAt ℂ (φ ∘ i ∘ j.symm) (g.symm w) := d j hj _ ⟨hw.1,hw.2⟩
  exact l.comp (t w)

variable [IsManifold 𝓘(ℂ) ω Z]

lemma expanded_manifold : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω Z _ (expanded Z) := by
  have aux (j k : OpenPartialHomeomorph Z ℂ)
      (hj : j ∈ @atlas ℂ _ Z _ (expanded Z)) (hk : k ∈ @atlas ℂ _ Z _ (expanded Z)) :
      ContDiffOn ℂ ω (k ∘ j.symm) (j.symm.trans k).source := by
    obtain ⟨j,hj,f,_,a,rfl⟩ := hj
    obtain ⟨k,hk,g,b,_,rfl⟩ := hk
    intro z hz
    have d := change_analytic hk hj (z := f.symm z) hz.1 hz.2
    exact ((b _).comp (d.comp (a z))).contDiffAt.contDiffWithinAt
  refine @IsManifold.mk ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω Z _ (expanded Z) (@HasGroupoid.mk ℂ _ Z _ (expanded Z) _ ?_)
  intro j k hj hk
  constructor
  · exact fun z hz => ((aux j k hj hk) z hz.1).mono (fun _ h => h.1)
  exact fun z hz => ((aux k j hk hj) z hz.1).mono (fun _ h => h.1)

def zoom (c : ℂ) (r : ℝ) (pr : 0 < r) : ℂ ≃ₜ ℂ where
  toFun z := (z - c) / (r:ℂ)
  invFun z := (r:ℂ) * z + c
  left_inv z := by field_simp; ring
  right_inv z := by field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [IsManifold 𝓘(ℂ) ω Z] in
lemma normalized (x : Z) : ∃ j ∈ @atlas ℂ _ Z _ (expanded Z), j.symm 0 = x ∧
    closedBall 0 2 ⊆ j.target := by
  let e := chartAt ℂ x
  have h : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨R,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds (e.map_source h))
  let f := zoom (e x) (R/2) (half_pos p)
  have a (z) : AnalyticAt ℂ f z := by
    change AnalyticAt ℂ (fun w => (w-e x)/((R/2:ℝ):ℂ)) z
    fun_prop (disch := positivity)
  have b (z) : AnalyticAt ℂ f.symm z := by
    change AnalyticAt ℂ (fun w => ((R/2:ℝ):ℂ) * w + e x) z
    fun_prop
  refine ⟨_,⟨e,chart_mem_atlas ℂ x,f,a,b,rfl⟩,?_,?_⟩
  · change e.symm (((R/2:ℝ):ℂ) * 0 + e x) = x
    simp [e.left_inv h]
  intro z hz
  change ((R/2:ℝ):ℂ) * z + e x ∈ e.target
  apply s
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (half_pos p)]
  have v : ‖z‖ ≤ 2 := by simpa using hz
  nlinarith

theorem bordered_disk [T2Space Z] [T2Space Y] [CompactSpace Y]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] [SecondCountableTopology Z]
    (h : Border i) (ex : ExteriorCharts i) (x : Z) :
    ∃ f : Z ≃ₜ DiskSpace, Hol (fun t => (f t).val) univ ∧ (f x).val = 0 ∧
      ∀ j ∈ atlas ℂ Z, ∀ z ∈ ball (0:ℂ) 1, back f z ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) z := by
  obtain ⟨e,he,zero,s⟩ := normalized x
  let P := @Patch.mk Z Y _ (expanded Z) _ i h e he s
  obtain ⟨f,d,b,r⟩ := @Patch.disk Z Y _ (expanded Z) _ i P _ _ _ expanded_manifold
    _ _ _ (expanded_exterior ex)
  refine ⟨f,fun j hj => d j (into_expanded hj),?_,fun j hj => r j (into_expanded hj)⟩
  rw [← zero]
  exact b
