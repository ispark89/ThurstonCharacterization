/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.PlaneDisk
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

def along : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
instance : along.NeBot := by unfold along; infer_instance
lemma along_le : along ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

lemma bounded_cluster {X : Type*} {F : ℕ → X → ℂ} {D : Set X}
    (b : ∀ x ∈ D, ∃ M, ∀ᶠ n in atTop, ‖F n x‖ ≤ M) :
    ∃ f : X → ℂ, ∀ x ∈ D, Tendsto (fun n => F n x) along (𝓝 (f x)) := by
  suffices ∀ x, ∃ y, x ∈ D → Tendsto (fun n => F n x) along (𝓝 y) by
    choose f h using this
    exact ⟨f,h⟩
  intro x
  by_cases m : x ∈ D
  · obtain ⟨M,h⟩ := b x m
    obtain ⟨y,_,t⟩ := (isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds
      ((Ultrafilter.of (atTop : Filter ℕ)).map (fun n => F n x)) (by
        apply le_principal_iff.mpr
        change ∀ᶠ n in along, F n x ∈ closedBall 0 M
        simpa only [mem_closedBall,dist_zero_right] using h.filter_mono along_le)
    exact ⟨y,fun _ => t⟩
  exact ⟨0,fun a => (m a).elim⟩

variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {M : ℝ}

lemma normal_limit (o : IsOpen U) (p : 0 < M)
    (d : ∀ᶠ n in along, DifferentiableOn ℂ (F n) U ∧ ∀ w ∈ U, ‖F n w‖ ≤ M)
    (t : ∀ w ∈ U, Tendsto (fun n => F n w) along (𝓝 (f w))) :
    TendstoLocallyUniformlyOn F f along U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he z hz
  obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp o z hz
  let K := (M+M)/r
  have kp : 0 < K := by unfold K; positivity
  have a : ∀ᶠ n in along, ∀ w ∈ ball z r, dist (F n w) (F n z) ≤ K * dist w z := by
    filter_upwards [d] with n hn
    intro w hw
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (hn.1.mono s) _ hw
    intro u hu
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hn.2 u (s hu)) (hn.2 z hz))
  refine ⟨ball z (min r (ε/3/K)),mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds _ (by positivity)),?_⟩
  filter_upwards [a,Metric.tendsto_nhds.mp (t z hz) (ε/3) (by positivity)] with n hn cn
  intro w hw
  obtain ⟨u,v⟩ := lt_min_iff.mp (mem_ball.mp hw)
  have b := le_of_tendsto ((t w (s u)).dist (t z hz)) (a.mono fun _ h => h w u)
  have l : K * dist w z < ε/3 := by rw [mul_comm]; exact (lt_div_iff₀ kp).mp v
  have q := dist_triangle (f w) (f z) (F n w)
  have q' := dist_triangle (f z) (F n z) (F n w)
  rw [dist_comm (f z) (F n z),dist_comm (F n z) (F n w)] at q'
  linarith [hn w u]

lemma min_boundary {g : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (d : DifferentiableOn ℂ g (closedBall z r))
    (nz : ∀ w ∈ closedBall z r, g w ≠ 0)
    (b : ∀ w ∈ sphere z r, ‖g z‖ < ‖g w‖) : False := by
  have h := d.inv nz
  have a : DiffContOnCl ℂ (fun w => (g w)⁻¹) (ball z r) :=
    ⟨h.mono ball_subset_closedBall,by rw [closure_ball _ hr.ne']; exact h.continuousOn⟩
  obtain ⟨w,m,t⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨z,mem_ball_self hr⟩ a
  rw [frontier_ball _ hr.ne'] at m
  have q : ‖(g z)⁻¹‖ ≤ ‖(g w)⁻¹‖ := t (subset_closure (mem_ball_self hr))
  rw [norm_inv,norm_inv] at q
  have l := one_div_lt_one_div_of_lt (norm_pos_iff.mpr
    (nz z (mem_closedBall_self hr.le))) (b w m)
  simp only [one_div] at l
  exact l.not_ge q

/-- A nonconstant limit cannot take a moving omitted value. -/
lemma omit_limit (o : IsOpen U) (d : ∀ᶠ n in along, DifferentiableOn ℂ (F n) U)
    (t : TendstoLocallyUniformlyOn F f along U) {z : ℂ} (m : z ∈ U)
    (nf : ¬ ∀ᶠ w in 𝓝 z, f w = f z) {v : ℕ → ℂ}
    (l : Tendsto v along (𝓝 (f z))) (a : ∀ᶠ n in along, ∀ w ∈ U, F n w ≠ v n) : False := by
  have df := t.differentiableOn d o
  have e := ((df.analyticAt (o.mem_nhds m)).eventually_eq_or_eventually_ne
    (show AnalyticAt ℂ (fun _ => f z) z from analyticAt_const)).resolve_left nf
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.mem_nhds m) (eventually_nhdsWithin_iff.mp e))
  have sub : closedBall z r ⊆ U := s.trans inter_subset_left
  have ss : sphere z r ⊆ U := sphere_subset_closedBall.trans sub
  obtain ⟨u,hu,b⟩ := (isCompact_sphere z r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le)
    (((df.continuousOn.mono ss).sub (continuousOn_const (c := f z))).norm)
  have pos : 0 < dist (f u) (f z) := dist_pos.mpr
    ((s (sphere_subset_closedBall hu)).2 (ne_of_mem_sphere hu hr.ne'))
  let δ := dist (f u) (f z) / 4
  have dp : 0 < δ := by unfold δ; positivity
  have un := (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp t _ ss (isCompact_sphere z r)
  obtain ⟨n,⟨⟨⟨dn,an⟩,tn⟩,ln⟩,cn⟩ := ((((d.and a).and
    (Metric.tendstoUniformlyOn_iff.mp un δ dp)).and (Metric.tendsto_nhds.mp l δ dp)).and
    (Metric.tendsto_nhds.mp (t.tendsto_at m) δ dp)).exists
  apply min_boundary (g := fun w => F n w - v n) hr ((dn.mono sub).sub_const _)
    (fun w hw => sub_ne_zero.mpr (an w (sub hw)))
  intro w hw
  rw [← dist_eq_norm,← dist_eq_norm]
  have bw : dist (f u) (f z) ≤ dist (f w) (f z) := by rw [dist_eq_norm,dist_eq_norm]; exact b hw
  have q := dist_triangle (F n z) (f z) (v n)
  rw [dist_comm (f z) (v n)] at q
  unfold δ at *
  linarith [tn w hw,dist_triangle (f w) (F n w) (f z),dist_triangle (F n w) (v n) (f z)]

namespace DiskExhaustion
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p : X}
    (a : DiskExhaustion X p) {g : X → ℂ}

lemma eventually_mem (x : X) : ∀ᶠ n in along, x ∈ a.D n := by
  obtain ⟨N,m⟩ := a.covers x
  exact ((eventually_ge_atTop N).filter_mono along_le).mono fun _ h => a.mono h m

lemma chart_limit (t : ∀ x, Tendsto (fun n => (a.maps n).F x) along (𝓝 (g x)))
    {j : OpenPartialHomeomorph X ℂ} (hj : j ∈ atlas ℂ X) {z : ℂ} (m : z ∈ j.target)
    :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ j.target ∧
      (∀ᶠ n in along, DifferentiableOn ℂ ((a.maps n).F ∘ j.symm) V ∧
        MapsTo j.symm V (a.D n)) ∧
      TendstoLocallyUniformlyOn (fun n => (a.maps n).F ∘ j.symm) (g ∘ j.symm) along V := by
  obtain ⟨k,h⟩ := a.covers (j.symm z)
  let V := j.target ∩ j.symm ⁻¹' a.D k
  have o : IsOpen V := j.continuousOn_symm.isOpen_inter_preimage j.open_target (a.maps k).op
  have b : ∀ᶠ n in along, DifferentiableOn ℂ ((a.maps n).F ∘ j.symm) V ∧
      MapsTo j.symm V (a.D n) := by
    filter_upwards [(eventually_ge_atTop k).filter_mono along_le] with n hn
    exact ⟨fun w hw => ((a.maps n).hol j hj w hw.1 (a.mono hn hw.2)).differentiableAt.differentiableWithinAt,
      fun _ hw => a.mono hn hw.2⟩
  refine ⟨V,o,⟨m,h⟩,inter_subset_left,b,normal_limit o zero_lt_one ?_ (fun w _ => t _)⟩
  filter_upwards [b] with n hn
  exact ⟨hn.1,fun w hw => (mem_ball_zero_iff.mp ((a.maps n).maps (hn.2 hw))).le⟩

lemma hol_limit (t : ∀ x, Tendsto (fun n => (a.maps n).F x) along (𝓝 (g x))) :
    Hol g univ := by
  intro j hj z m _
  obtain ⟨V,o,b,_,d,l⟩ := a.chart_limit t hj m
  exact (l.differentiableOn (d.mono fun _ h => h.1) o).analyticAt (o.mem_nhds b)

lemma inj_limit [T2Space X] [PreconnectedSpace X]
    (t : ∀ x, Tendsto (fun n => (a.maps n).F x) along (𝓝 (g x)))
    (nc : ¬ ∀ x y, g x = g y) : Function.Injective g := by
  intro x y e
  by_contra n
  let j := chartAt ℂ x
  have hj := chart_mem_atlas ℂ x
  have m : x ∈ j.source := mem_chart_source _ _
  obtain ⟨V,o,b,s,d,l⟩ := a.chart_limit t hj (j.map_source m)
  let W := V ∩ j.symm ⁻¹' {y}ᶜ
  have ow : IsOpen W := (j.continuousOn_symm.mono s).isOpen_inter_preimage o isOpen_compl_singleton
  have u : j x ∈ W := ⟨b,by simpa only [mem_preimage,j.left_inv m,mem_compl_iff,mem_singleton_iff]⟩
  apply omit_limit ow (d.mono fun _ h => h.1.mono inter_subset_left) (l.mono inter_subset_left)
    u ((a.hol_limit t).not_flat nc hj m) (v := fun k => (a.maps k).F y)
  · rw [Function.comp_apply,j.left_inv m,e]; exact t y
  filter_upwards [d,a.eventually_mem y] with k hk hy
  exact fun _ hw q => hw.2 ((a.maps k).inj (hk.2 hw.1) hy q)
end DiskExhaustion
end Uniformization.Perron
