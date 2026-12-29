/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.NormalizeChart
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p : X} {D E : Set X}

structure DiskMap (D : Set X) (p : X) where
  op : IsOpen D
  center : p ∈ D
  F : X → ℂ
  L : ℂ → X
  hol : Hol F D
  maps : MapsTo F D (ball 0 1)
  zero : F p = 0
  inv : MapsTo L (ball 0 1) D
  left : LeftInvOn L F D
  right : RightInvOn L F (ball 0 1)
  cont : ContinuousOn L (ball 0 1)
  analytic : ∀ j ∈ atlas ℂ X, ∀ z ∈ ball (0:ℂ) 1, L z ∈ j.source → AnalyticAt ℂ (j ∘ L) z

theorem domain_map [T2Space X] [IsManifold 𝓘(ℂ) ω X]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (U : Opens X) [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    [SecondCountableTopology U] {i : U → Y} (h : Border i) (ex : ExteriorCharts i)
    (x : U) : Nonempty (DiskMap (U : Set X) x.val) := by
  obtain ⟨f,a,z,q⟩ := bordered_disk h ex x
  let F (y : X) := if b : y ∈ U then (f ⟨y,b⟩).val else 0
  let L (w : ℂ) := (back f w).val
  have r (y : U) : F y.val = (f y).val := by simp [F]
  have m (w) : L w ∈ U := (back f w).property
  have l (w) (hw : w ∈ ball (0:ℂ) 1) : L w = (f.symm ⟨w,hw⟩).val := by
    simp only [L,back,dite_eq_left hw]
  have c : ContinuousOn L (ball 0 1) := fun w hw =>
    (continuous_subtypeVal.continuousAt.comp (back_cont f hw)).continuousWithinAt
  refine ⟨⟨U.isOpen,x.property,F,L,?_,?_,(r x).trans z,fun w _ => m w,?_,?_,c,?_⟩⟩
  · intro j hj w hw hy
    let y : U := ⟨_,hy⟩
    let e := chartAt ℂ y.val
    let k := chartAt ℂ y
    have v : j.symm w ∈ e.source := mem_chart_source ℂ y.val
    have d := change_analytic (chart_mem_atlas ℂ y.val) hj hw v
    have t : (e ∘ j.symm) w ∈ k.target := k.map_source (mem_chart_source _ y)
    have a' := a k (chart_mem_atlas ℂ y) _ t (mem_univ _)
    apply (AnalyticAt.comp (f := e ∘ j.symm) a' d).congr
    filter_upwards [(j.symm.continuousAt hw) (U.isOpen.mem_nhds hy),
      (j.symm.continuousAt hw) (e.open_source.mem_nhds v)] with u hu hv
    let b : U := ⟨j.symm u,hu⟩
    have j' : b ∈ k.source := ⟨trivial,hv⟩
    exact (congrArg (fun t => (f t).val) (k.left_inv j')).trans (r b).symm
  · intro y hy
    rw [show F y = _ from r ⟨y,hy⟩]
    exact (f _).property
  · intro y hy
    let t : U := ⟨y,hy⟩
    change L (F t.val) = t.val
    rw [r,l _ (f t).property,f.symm_apply_apply]
  · intro w hw
    rw [l _ hw,r,f.apply_symm_apply]
  intro j hj w hw hy
  let y := back f w
  let e := chartAt ℂ y.val
  let k := chartAt ℂ y
  have a' := q k (chart_mem_atlas ℂ y) w hw (mem_chart_source ℂ y)
  have t : L w ∈ e.source := mem_chart_source ℂ y.val
  have v := change_analytic hj (chart_mem_atlas ℂ y.val) (e.map_source t)
    (by rwa [e.left_inv t])
  apply (AnalyticAt.comp (f := e ∘ L) v a').congr
  filter_upwards [(c.continuousAt (isOpen_ball.mem_nhds hw)) (e.open_source.mem_nhds t)] with u hu
  exact congrArg j (e.left_inv hu)

namespace DiskMap
variable (f : DiskMap D p) (g : DiskMap E p)

lemma inj : InjOn f.F D := f.left.injOn

lemma nz {y : X} (a : y ∈ D) (n : y ≠ p) : f.F y ≠ 0 :=
  fun e => n (f.inj a f.center (e.trans f.zero.symm))

lemma transition (s : D ⊆ E) : AnalyticOnNhd ℂ (g.F ∘ f.L) (ball 0 1) := by
  intro w hw
  let j := chartAt ℂ (f.L w)
  have h : f.L w ∈ j.source := mem_chart_source _ _
  have hj : j ∈ atlas ℂ X := chart_mem_atlas _ _
  have t := f.analytic j hj w hw h
  have a := g.hol j hj _ (j.map_source h) (by rw [j.left_inv h];exact s (f.inv hw))
  apply (AnalyticAt.comp (f := j ∘ f.L) a t).congr
  filter_upwards [(f.cont.continuousAt (isOpen_ball.mem_nhds hw)) (j.open_source.mem_nhds h)] with z hz
  exact congrArg g.F (j.left_inv hz)

lemma schwarz (s : D ⊆ E) (y : X) (hy : y ∈ D) : ‖g.F y‖ ≤ ‖f.F y‖ := by
  have z : (g.F ∘ f.L) 0 = 0 := by
    have a := f.left f.center
    rw [f.zero] at a
    rw [Function.comp_apply,a,g.zero]
  have q := Complex.norm_le_norm_of_mapsTo_ball (f.transition g s).differentiableOn
    ((g.maps.comp (f.inv.mono_right s)).mono_right ball_subset_closedBall) z
    (mem_ball_zero_iff.mp (f.maps hy))
  rwa [Function.comp_apply,f.left hy] at q

variable {e : OpenPartialHomeomorph X ℂ}

lemma deriv_ne (he : e ∈ atlas ℂ X) (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p) :
    deriv (f.F ∘ e.symm) 0 ≠ 0 := by
  have a : e.symm 0 ∈ D := z.symm ▸ f.center
  apply Surface.SphereQuadratic.derivative_of_injective (f.hol e he 0 m a)
    (inter_mem (e.open_target.mem_nhds m) ((e.symm.continuousAt m) (f.op.mem_nhds a)))
  exact fun _ h _ k eq => e.symm.injOn h.1 k.1 (f.inj h.2 k.2 eq)

lemma deriv_le (s : D ⊆ E) (he : e ∈ atlas ℂ X) (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p) :
    ‖deriv (g.F ∘ e.symm) 0‖ ≤ ‖deriv (f.F ∘ e.symm) 0‖ := by
  let H := g.F ∘ f.L
  have a := f.transition g s
  have zf : (f.F ∘ e.symm) 0 = 0 := by rw [Function.comp_apply,z,f.zero]
  have hz : H 0 = 0 := by
    have q := f.left f.center
    rw [f.zero] at q
    exact (congrArg g.F q).trans g.zero
  have b : ‖deriv H 0‖ ≤ 1 := by
    apply Complex.norm_deriv_le_one_of_mapsTo_ball a.differentiableOn _ zero_lt_one
    rw [show (g.F ∘ f.L) 0 = 0 from hz]
    exact (g.maps.comp (f.inv.mono_right s)).mono_right ball_subset_closedBall
  have h : e.symm 0 ∈ D := z.symm ▸ f.center
  have eq : g.F ∘ e.symm =ᶠ[𝓝 0] H ∘ (f.F ∘ e.symm) := by
    filter_upwards [(e.symm.continuousAt m) (f.op.mem_nhds h)] with w hw
    exact congrArg g.F (f.left hw).symm
  rw [eq.deriv_eq,deriv_comp 0 (show DifferentiableAt ℂ H ((f.F ∘ e.symm) 0) by
    rw [zf];exact (a _ (mem_ball_self zero_lt_one)).differentiableAt)
    (f.hol e he _ m h).differentiableAt,norm_mul,zf]
  exact mul_le_of_le_one_left (norm_nonneg _) b
