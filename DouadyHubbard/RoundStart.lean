/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Compress
public import Foundations.RiemannSurfaces.QuadraticDifferentials.CylinderSystems
@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter Topology Function
open scoped Manifold OnePoint Thurston.Sphere
noncomputable section
namespace DouadyHubbard.Initial
open SphereQuadratic Surface.Pants Surface.Separation Surface.Annulus Surface.Peripheral
variable {P C W : Set Y} {p q : Y}
open Surface.Orientation
private def ringMap (z : ℂ) (r : ℝ) (t : ℂ) := z + r * Complex.exp (t * period)

private theorem ring_radius (z t : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖ringMap z r t - z‖ = r * Real.exp (-(2 * Real.pi * t.im)) := by
  rw [ringMap,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,Complex.norm_exp]
  congr 2
  simp [period]
  ring

private theorem ring_period (z : ℂ) (r : ℝ) (t : ℂ) : ringMap z r (t+1) = ringMap z r t := by
  rw [ringMap,ringMap,add_mul,one_mul,Complex.exp_periodic]

private theorem ring_simple (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Surface.Curves.Simple (fun t : ℝ => (ringMap z r t : Y)) := by
  refine ⟨OnePoint.continuous_coe.comp (by unfold ringMap; fun_prop),?_,?_⟩
  · intro t
    simp [ring_period]
  · intro s t e
    have eq := OnePoint.coe_injective e
    have rr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    obtain ⟨n,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ rr (add_left_cancel (a := z) eq))
    have nz : period ≠ 0 := by
      unfold period
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    refine ⟨n,Complex.ofReal_injective (mul_right_cancel₀ nz ?_)⟩
    rw [Complex.ofReal_add,Complex.ofReal_intCast,add_mul]
    exact h


def disk (z : ℂ) (r : ℝ) : Set Y := OnePoint.some '' Metric.ball z r

theorem disk_open (z : ℂ) (r : ℝ) : IsOpen (disk z r) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem round_start (z : ℂ) {H R : ℝ} (hp : 0 < H) (rp : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Set Y, (∀ x ∈ P, x ∈ disk z R → x ∈ disk z δ) →
    ∃ A : Cylinder P, A.modulus = H ∧ A.region ⊆ disk z R \ disk z δ ∧
      Nonempty (A.core ≃ₜ Circle) ∧
      ∀ y ∈ disk z δ, disk z δ ⊆ side A.core y ∧ side A.core y ⊆ disk z R := by
  let r := R / Real.exp (Real.pi * H)
  have hr : 0 < r := by unfold r; positivity
  let δ := r * Real.exp (-(Real.pi * H))
  have dr : δ < r := mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith))
  have rr : r < R := (div_lt_self rp (Real.one_lt_exp_iff.mpr (by positivity)))
  refine ⟨δ,by unfold δ; positivity,fun P av => ?_⟩
  have band (t : ℂ) (ht : t ∈ strip H) : (ringMap z r t : Y) ∈ disk z R \ disk z δ := by
    have lt := abs_lt.mp (show |t.im| < H/2 from ht)
    have hi : r * Real.exp (Real.pi * H) = R := div_mul_cancel₀ _ (Real.exp_ne_zero _)
    simp only [disk,OnePoint.coe_injective.mem_set_image,Set.mem_sdiff,Metric.mem_ball,dist_eq_norm,ring_radius _ _ hr]
    constructor
    · rw [← hi,mul_lt_mul_iff_right₀ hr,Real.exp_lt_exp]
      linarith [mul_lt_mul_of_pos_left lt.1 Real.pi_pos]
    · unfold δ
      rw [mul_lt_mul_iff_right₀ hr,Real.exp_lt_exp]
      linarith [mul_lt_mul_of_pos_left lt.2 Real.pi_pos]
  let A : Cylinder P :=
    { h := H
      c := 1
      hpos := hp
      cpos := one_pos
      g := OnePoint.some ∘ ringMap z r
      hol := by
        have c := (mdifferentiable_chart («I» := 𝓘(ℂ)) ((0 : ℂ) : Y)).2
        rw [chart_coe] at c
        have d : Differentiable ℂ (ringMap z r) := by unfold ringMap; fun_prop
        exact c.comp d.mdifferentiable.mdifferentiableOn (fun t _ => by trivial)
      avoids := fun t ht h => (band t ht).2 (av _ h (band t ht).1)
      embedded := by
        intro t _ w _
        have nz : period ≠ 0 := by unfold period; exact mul_ne_zero (by positivity) Complex.I_ne_zero
        have nzr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        simp only [comp_apply, OnePoint.coe_injective.eq_iff,ringMap,add_right_inj,
          mul_right_inj' nzr,Complex.exp_eq_exp_iff_exists_int,Complex.ofReal_one,mul_one]
        exact exists_congr fun n => by rw [← add_mul, mul_left_inj' nz] }
  refine ⟨A,div_one _,image_subset_iff.mpr band,(ring_simple z hr).circle,?_⟩
  have bd : OnePoint.some '' Metric.sphere z r = A.core := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [Metric.mem_sphere,dist_eq_norm] at hw
      let u : ℂ := (w-z) / r
      have un : ‖u‖ = 1 := by simp [u,hw,abs_of_pos hr,hr.ne']
      have e : (↑((Complex.log u).im / (2 * Real.pi)) : ℂ) * period = Complex.log u := by
        have re : (Complex.log u).re = 0 := by rw [Complex.log_re,un,Real.log_one]
        rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,period,← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
        simpa [re] using Complex.re_add_im (Complex.log u)
      refine ⟨(Complex.log u).im / (2 * Real.pi),congrArg OnePoint.some ?_⟩
      rw [ringMap,e,Complex.exp_log (by exact norm_ne_zero_iff.mp (by rw [un]; norm_num))]
      unfold u
      rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne'),add_sub_cancel]
    · rintro ⟨s,rfl⟩
      refine ⟨ringMap z r s,?_,rfl⟩
      rw [Metric.mem_sphere,dist_eq_norm,ring_radius _ _ hr]
      simp
  intro y hy
  let k : ℂ → Y := OnePoint.some
  have ck : Continuous k := OnePoint.continuous_coe
  have ik : Injective k := OnePoint.coe_injective
  have small : disk z δ ⊆ disk z r := image_mono (Metric.ball_subset_ball dr.le)
  have dc : disk z r ⊆ A.coreᶜ := by
    rw [← bd]
    rintro _ ⟨x,hx,rfl⟩ ⟨w,hw,eq⟩
    obtain rfl := ik eq
    exact (Metric.mem_ball.mp hx).ne (Metric.mem_sphere.mp hw)
  let B := k '' Metric.closedBall z r
  have cb : IsClosed B := ((isCompact_closedBall _ _).image ck).isClosed
  have sep : Disjoint (disk z r) Bᶜ := disjoint_left.mpr fun _ hx h => h (image_mono Metric.ball_subset_closedBall hx)
  have sub : side A.core y ⊆ disk z r ∪ Bᶜ := by
    intro x hx
    by_cases h : x ∈ B
    · left
      obtain ⟨t,ht,rfl⟩ := h
      refine ⟨t,Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp ht) ?_),rfl⟩
      intro eq
      apply side_sub y A.core hx
      rw [← bd]
      exact mem_image_of_mem _ (Metric.mem_sphere.mpr eq)
    · exact Or.inr h
  exact ⟨small.trans (((convex_ball z r).isPreconnected.image k ck.continuousOn).subset_connectedComponentIn (small hy) dc),
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union (disk_open z r) cb.isOpen_compl sep sub
      ⟨y,mem_connectedComponentIn (dc (small hy)),small hy⟩).trans (image_mono (Metric.ball_subset_ball rr.le))⟩
end DouadyHubbard.Initial
end
