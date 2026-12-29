/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.NormalLimit
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

lemma moving_fixed {H : ℕ → ℂ → ℂ} {h : ℂ → ℂ} {V : Set ℂ}
    (o : IsOpen V) (t : TendstoLocallyUniformlyOn H h along V)
    {z : ℂ} (m : z ∈ V) (c : ContinuousAt h z)
    {u : ℕ → ℂ} (l : Tendsto u along (𝓝 z)) (q : ∀ᶠ n in along, H n (u n) = z) :
    h z = z := by
  apply tendsto_nhds_unique (c.tendsto.comp l)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨W,w,b⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp t ε he z m
  rw [o.nhdsWithin_eq m] at w
  filter_upwards [l w,b,q] with n hn bn qn
  simpa only [qn,Function.comp_apply] using bn (u n) hn

lemma disk_onto {H : ℕ → ℂ → ℂ}
    (d : ∀ n, DifferentiableOn ℂ (H n) (ball 0 1))
    (b : ∀ n, MapsTo (H n) (ball 0 1) (ball 0 1))
    {V : Set ℂ} (o : IsOpen V) (s : V ⊆ ball 0 1) (m : (0:ℂ) ∈ V)
    (fix : ∀ z ∈ V, ∃ u, Tendsto u along (𝓝 z) ∧ ∀ᶠ n in along, H n (u n) = z) :
    ∀ z ∈ ball (0:ℂ) 1, ∃ n, ∃ w ∈ ball (0:ℂ) 1, H n w = z := by
  obtain ⟨h,t⟩ := bounded_cluster (F := H) (D := ball 0 1)
    (fun x hx => ⟨1,.of_forall fun n => (mem_ball_zero_iff.mp (b n hx)).le⟩)
  have l := normal_limit isOpen_ball zero_lt_one
    (.of_forall fun n => ⟨d n,fun _ hw => (mem_ball_zero_iff.mp (b n hw)).le⟩) t
  have dh := l.differentiableOn (.of_forall d) isOpen_ball
  have eq : EqOn h id (ball 0 1) := by
    apply (dh.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_id (convex_ball _ _).isPreconnected (s m)
    filter_upwards [o.mem_nhds m] with z hz
    obtain ⟨u,a,q⟩ := fix z hz
    exact moving_fixed isOpen_ball l (s hz) (dh.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (s hz))) a q
  intro z hz
  by_contra! bad
  have nf : ¬ ∀ᶠ w in 𝓝 z, h w = h z := by
    intro a
    obtain ⟨w,⟨hw,e⟩,n⟩ := (((eventually_mem_nhds_iff.mpr (isOpen_ball.mem_nhds hz)).and a
      |>.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {z}ᶜ))).exists
    exact n ((eq (mem_of_mem_nhds hw)).symm.trans (e.trans (eq hz)))
  exact omit_limit isOpen_ball (.of_forall d) l hz nf (v := fun _ => z)
    (by rw [eq hz]; exact tendsto_const_nhds) (.of_forall bad)

namespace DiskExhaustion
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p : X}
    (a : DiskExhaustion X p) {g : X → ℂ}

lemma reverse_diff (hg : Hol g univ) (n : ℕ) :
    DifferentiableOn ℂ (g ∘ (a.maps n).L) (ball 0 1) := by
  let f := a.maps n
  intro w hw
  let j := chartAt ℂ (f.L w)
  have h : f.L w ∈ j.source := mem_chart_source _ _
  have t := f.analytic j (chart_mem_atlas _ _) w hw h
  have u := hg j (chart_mem_atlas _ _) _ (j.map_source h) (mem_univ _)
  suffices AnalyticAt ℂ (g ∘ f.L) w from this.differentiableAt.differentiableWithinAt
  apply (AnalyticAt.comp (f := j ∘ f.L) u t).congr
  filter_upwards [(f.cont.continuousAt (isOpen_ball.mem_nhds hw)) (j.open_source.mem_nhds h)] with z hz
  exact congrArg g (j.left_inv hz)


lemma limit_zero (t : ∀ x, Tendsto (fun n => (a.maps n).F x) along (𝓝 (g x))) :
    g p = 0 := by
  apply tendsto_nhds_unique (t p)
  simp only [DiskMap.zero]; exact tendsto_const_nhds

lemma limit_ball (t : ∀ x, Tendsto (fun n => (a.maps n).F x) along (𝓝 (g x))) (x : X) :
    g x ∈ ball 0 1 := by
  obtain ⟨N,b⟩ := a.covers x
  apply mem_ball_zero_iff.mpr
  apply lt_of_le_of_lt _ (mem_ball_zero_iff.mp ((a.maps N).maps b))
  apply le_of_tendsto (t x).norm
  filter_upwards [(eventually_ge_atTop N).filter_mono along_le] with n hn
  exact (a.maps N).schwarz (a.maps n) (a.mono hn) x b

variable [T2Space X] [PreconnectedSpace X]
theorem disk_of_limit (t : ∀ x, Tendsto (fun n => (a.maps n).F x) along (𝓝 (g x)))
    (nc : ¬ ∀ x y, g x = g y) :
    ∃ f : X ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f p).val = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ z ∈ ball (0:ℂ) 1, back f z ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) z := by
  have d := a.hol_limit t
  have z := a.limit_zero t
  have b := a.limit_ball t
  have op := d.open_map nc
  have onto := disk_onto (a.reverse_diff d) (fun n _ _ => b _) op.isOpen_range
    (range_subset_iff.mpr b) ⟨p,z⟩ (by
      rintro _ ⟨x,rfl⟩
      refine ⟨_,t x,?_⟩
      filter_upwards [a.eventually_mem x] with n hn
      exact congrArg g ((a.maps n).left hn))
  have bij : Function.Bijective (codRestrict g _ b) := by
    refine ⟨fun _ _ e => a.inj_limit t nc (congrArg Subtype.val e),?_⟩
    intro y
    obtain ⟨n,w,_,e⟩ := onto _ y.property
    exact ⟨(a.maps n).L w,Subtype.ext e⟩
  let f := (Equiv.ofBijective _ bij).toHomeomorphOfContinuousOpen (d.cont.codRestrict b)
    (op.codRestrict b)
  exact ⟨f,d,z,inverse_hol f d⟩

omit [T2Space X] [PreconnectedSpace X] in
lemma cluster : ∃ g : X → ℂ, ∀ x, Tendsto (fun n => (a.maps n).F x) along (𝓝 (g x)) := by
  have h (x : X) : ∀ᶠ n in atTop, ‖(a.maps n).F x‖ ≤ 1 := by
    obtain ⟨k,m⟩ := a.covers x
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (mem_ball_zero_iff.mp ((a.maps n).maps (a.mono hn m))).le
  obtain ⟨g,t⟩ := bounded_cluster (F := fun n => (a.maps n).F) (D := univ)
    (fun x _ => ⟨1,h x⟩)
  exact ⟨g,fun x => t x (mem_univ _)⟩

include a in
theorem disk_of_bounded {h : X → ℂ} (d : Hol h univ) {M : ℝ}
    (b : ∀ x, ‖h x‖ ≤ M) (nc : ¬ ∀ x y, h x = h y) :
    ∃ f : X ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f p).val = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ z ∈ ball (0:ℂ) 1, back f z ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) z := by
  obtain ⟨g,t⟩ := a.cluster
  apply a.disk_of_limit t
  intro c
  apply nc
  suffices ∀ x, h x = h p from fun x y => (this x).trans (this y).symm
  intro x
  apply dist_le_zero.mp
  have l := (t x).norm
  rw [c x p,a.limit_zero t,norm_zero] at l
  have lim := l.const_mul (M+M)
  rw [mul_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [a.eventually_mem x] with n hn
  have u : MapsTo (h ∘ (a.maps n).L) (ball 0 1)
      (closedBall ((h ∘ (a.maps n).L) 0) (M+M)) := by
    intro w _
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (b _) (b _))
  have q := Complex.dist_le_div_mul_dist_of_mapsTo_ball (a.reverse_diff d n) u ((a.maps n).maps hn)
  have v := (a.maps n).left (a.maps n).center
  rw [(a.maps n).zero] at v
  simpa only [Function.comp_apply,(a.maps n).left hn,v,div_one,dist_zero_right] using q

end DiskExhaustion

theorem hyperbolic_uniformization {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] [SimplyConnectedSpace M]
    [SecondCountableTopology M] [NoncompactSpace M] (p : M)
    {h : M → ℂ} (d : Hol h univ) {B : ℝ} (b : ∀ x, ‖h x‖ ≤ B)
    (nc : ¬ ∀ x y, h x = h y) :
    ∃ f : M ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f p).val = 0 ∧
      ∀ j ∈ atlas ℂ M, ∀ z ∈ ball (0:ℂ) 1, back f z ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) z :=
  (noncompact_exhaustion p).some.disk_of_bounded d b nc


/-- A positive logarithmic potential suffices. No compactness of its
superlevel sets is required. -/
theorem uniformize_of_positive_potential {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X]
    [SecondCountableTopology X] [NoncompactSpace X] (p : X)
    {e : OpenPartialHomeomorph X ℂ} {R : ℝ} {G : X → ℝ}
    (he : e ∈ atlas ℂ X) (rp : 0 < R) (s : ball 0 R ⊆ e.target)
    (d : HarmonicOff G (e.symm 0)) (reg : HarmonicOnNhd ((G ∘ e.symm) + pole 0) (ball 0 R))
    (pos : ∀ x ≠ e.symm 0, 0 < G x) :
    ∃ f : X ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f p).val = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ z ∈ ball (0:ℂ) 1, back f z ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) z := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨F,h,z,b,v⟩ := develop he rp s d reg
  apply hyperbolic_uniformization p h (B := 1)
  · intro x
    by_cases n : x = e.symm 0
    · simp [n,z]
    rw [v x n]
    exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (pos x n))).le
  intro c
  have eq : F ∘ e.symm = fun _ => (0:ℂ) := funext fun w => (c _ _).trans z
  rw [eq,deriv_const',norm_zero] at b
  exact (Real.exp_pos _).ne b

theorem uniformize_or_diverge {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X]
    [SecondCountableTopology X] [NoncompactSpace X] {p : X} (a : DiskExhaustion X p)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X)
    (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p) :
    (∃ f : X ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f p).val = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ w ∈ ball (0:ℂ) 1, back f w ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) w) ∨
    ∀ x, Tendsto (fun n => a.green e n x) atTop atTop := by
  subst p
  rcases a.alternative he m rfl with ⟨G,d,b,_,R,r,s,h⟩|l
  · exact Or.inl (uniformize_of_positive_potential _ he r s d h b)
  exact Or.inr l

end Uniformization.Perron
