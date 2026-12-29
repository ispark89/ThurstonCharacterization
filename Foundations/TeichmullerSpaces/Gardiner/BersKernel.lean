/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersJets
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
open Set Filter Topology Metric MeasureTheory Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Beltrami Surface.SphereQuadratic

private theorem upper_dist {w z : ℂ} (hw : w.im < 0) (hz : z ∈ Collar.halfPlane) :
    -w.im ≤ ‖z-w‖ := by
  have h : 0 < z.im := hz
  have a := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_im,abs_of_nonneg (by linarith : 0 ≤ z.im-w.im)] at a
  linarith

/-- On the upper half-plane a cubic Cauchy power with pole in the lower
half-plane is integrable. The same bound controls nearby poles. -/
theorem upper_cubic {w : ℂ} (hw : w.im < 0) :
    IntegrableOn (fun z : ℂ => (‖z-w‖^3)⁻¹) Collar.halfPlane := by
  let R := 2*‖w‖+2
  have R1 : 1 < R := by dsimp [R]; linarith [norm_nonneg w]
  have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have a : IntegrableOn (fun z : ℂ => (‖z-w‖^3)⁻¹) (Collar.halfPlane ∩ ball 0 R) := by
    apply (integrableOn_const (C := ((-w.im)^3)⁻¹)
      ((measure_mono inter_subset_right |>.trans_lt (measure_ball_lt_top)).ne)).mono'
      (by fun_prop)
    filter_upwards [ae_restrict_mem (op.measurableSet.inter measurableSet_ball)] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have wpos : 0 < -w.im := neg_pos.mpr hw
    have zpos : 0 < ‖z-w‖ := wpos.trans_le (upper_dist hw hz.1)
    exact (inv_le_inv₀ (pow_pos zpos _) (pow_pos wpos _)).mpr
      (pow_le_pow_left₀ wpos.le (upper_dist hw hz.1) _)
  have b : IntegrableOn (fun z : ℂ => (‖z-w‖^3)⁻¹) (ball 0 R)ᶜ := by
    apply ((cubic_tail R R1).const_mul 8).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have rn : R ≤ ‖z‖ := by simpa only [mem_compl_iff,mem_ball_zero_iff,not_lt] using hz
    have nz : 0 < ‖z‖ := by linarith
    have near : ‖z‖ ≤ 2*‖z-w‖ := by dsimp [R] at rn; linarith [norm_sub_norm_le z w]
    have nz' : 0 < ‖z-w‖ := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have ee := pow_le_pow_left₀ (norm_nonneg z) near 3
    have v : (‖z‖^3)⁻¹ * 8 = 8 / ‖z‖^3 := by ring
    rw [← mul_comm, pow_succ] at v ⊢
    rw [← div_eq_inv_mul,inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [show (2*‖z-w‖)^3 = 8*‖z-w‖^3 by ring]
  exact (a.union b).mono_set (fun z hz => by
    by_cases h : z ∈ ball (0:ℂ) R
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr h)

def upperJ (μ : Coeff) (w v : ℂ) : ℂ :=
  ∫ z in Collar.halfPlane, μ z / ((z-w)^2 * (z-v))

private theorem norm_bound_near {w v z : ℂ} (hw : w.im < 0)
    (hv : v ∈ ball w (-w.im/2)) (hz : z ∈ Collar.halfPlane) :
    ‖z-w‖ ≤ 2*‖z-v‖ := by
  have d := upper_dist hw hz
  have d' := mem_ball.mp hv
  rw [dist_eq_norm] at d'
  have e := norm_sub_le (z-v) (w-v)
  rw [show z-v-(w-v) = z-w by ring,norm_sub_rev w v] at e
  linarith

private theorem near_ne {w v z : ℂ} (hw : w.im < 0)
    (hv : v ∈ ball w (-w.im/2)) (hz : z ∈ Collar.halfPlane) :
    z-v ≠ 0 := by
  have a := norm_bound_near hw hv hz
  have b := upper_dist hw hz
  exact norm_ne_zero_iff.mp (by linarith : ‖z-v‖ ≠ 0)

private theorem J_integrable (μ : Coeff) {w v : ℂ} (hw : w.im < 0)
    (hv : v ∈ ball w (-w.im/2)) :
    IntegrableOn (fun z => μ z / ((z-w)^2 * (z-v))) Collar.halfPlane := by
  have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
  apply ((upper_cubic hw).const_mul (2*‖μ‖)).mono'
    (by exact ((Lp.stronglyMeasurable μ).measurable.div (by fun_prop)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae (ae_bound μ)] with z hz hμ
  have a := upper_dist hw hz
  have b := norm_bound_near hw hv hz
  have p : 0 < ‖z-w‖ := by linarith
  have q : 0 < ‖z-v‖ := by linarith
  rw [norm_div,norm_mul,norm_pow,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ ‖μ‖ * ‖z-w‖^3 := mul_le_mul_of_nonneg_right hμ (by positivity)
    _ = (‖μ‖ * ‖z-w‖^2) * ‖z-w‖ := by ring
    _ ≤ (‖μ‖ * ‖z-w‖^2) * (2*‖z-v‖) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

/-- Differentiation of the regularized Cauchy integral. The original
linear terms in the normalized velocity cancel under the Schwarzian. -/
theorem upperJ_derivative (μ : Coeff) {w v : ℂ} (hw : w.im < 0)
    (hv : v ∈ ball w (-w.im/2)) :
    HasDerivAt (upperJ μ w)
      (∫ z in Collar.halfPlane, μ z / ((z-w)^2 * (z-v)^2)) v := by
  have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
  let F (u z : ℂ) := μ z / ((z-w)^2 * (z-u))
  let G (u z : ℂ) := μ z / ((z-w)^2 * (z-u)^2)
  have ms (u : ℂ) : AEStronglyMeasurable (F u) (volume.restrict Collar.halfPlane) :=
    ((Lp.stronglyMeasurable μ).measurable.div (by fun_prop)).aestronglyMeasurable
  have gs : AEStronglyMeasurable (G v) (volume.restrict Collar.halfPlane) :=
    ((Lp.stronglyMeasurable μ).measurable.div (by fun_prop)).aestronglyMeasurable
  have bd : ∀ᵐ z ∂volume.restrict Collar.halfPlane, ∀ u ∈ ball w (-w.im/2),
      ‖G u z‖ ≤ (4*‖μ‖ / (-w.im)) * (‖z-w‖^3)⁻¹ := by
    filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae (ae_bound μ)] with z hz hμ u hu
    have a := upper_dist hw hz
    have b := norm_bound_near hw hu hz
    have p : 0 < ‖z-w‖ := by linarith
    have q : 0 < ‖z-u‖ := by linarith
    have a' : 0 < -w.im := by linarith
    change ‖μ z / ((z-w)^2 * (z-u)^2)‖ ≤ _
    rw [norm_div,norm_mul,norm_pow,norm_pow,← div_eq_mul_inv,div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have c : ‖z-w‖^2 ≤ 4*‖z-u‖^2 := by nlinarith
    have m : ‖μ z‖ * (-w.im) * ‖z-w‖^3 ≤ ‖μ‖*‖z-w‖^4 := by
      calc
        _ ≤ ‖μ‖ * ‖z-w‖ * ‖z-w‖^3 := by gcongr
        _ = _ := by ring
    have n := mul_le_mul_of_nonneg_left c (show 0 ≤ ‖μ‖*‖z-w‖^2 by positivity)
    nlinarith
  have diff : ∀ᵐ z ∂volume.restrict Collar.halfPlane, ∀ u ∈ ball w (-w.im/2),
      HasDerivAt (F · z) (G u z) u := by
    filter_upwards [ae_restrict_mem op.measurableSet] with z hz u hu
    have nz := near_ne hw hu hz
    have a := (hasDerivAt_const u z).sub (hasDerivAt_id u)
    have d := (hasDerivAt_inv nz).comp u a
    have e := d.const_mul (μ z/(z-w)^2)
    convert e using 1
    · funext y
      simp only [F,Function.comp_def]
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [G,zero_sub,neg_neg,mul_one,mul_neg,div_eq_mul_inv,mul_inv_rev]
      ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds hv)
    (Eventually.of_forall ms) (J_integrable μ hw hv) gs bd
    ((upper_cubic hw).const_mul _) diff).2

private theorem upperVelocity (μ : Coeff)
    (zero : ∀ᵐ z : ℂ, z ∉ Collar.halfPlane → μ z = 0) (w : ℂ) :
    rayVelocity μ w = -(1/(Real.pi:ℂ)) * ∫ z in Collar.halfPlane, μ z * normalizedKernel w z := by
  unfold rayVelocity
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  filter_upwards [zero] with z h hz
  rw [h hz,zero_mul]

/-- The normalized Cauchy velocity is affine in the spatial variable up
to a quadratic multiple of the regularized integral. This cancellation
avoids differentiating the simple poles at zero and one. -/
theorem velocity_local (μ : Coeff) (zero : ∀ᵐ z : ℂ, z ∉ Collar.halfPlane → μ z = 0)
    {w : ℂ} (hw : w.im < 0) :
    ∃ b : ℂ, ∀ᶠ v in 𝓝 w, rayVelocity μ v =
      rayVelocity μ w + b*(v-w) - (1/(Real.pi:ℂ))*((v-w)^2 * upperJ μ w v) := by
  let a := w + ((-w.im/4 : ℝ):ℂ)
  have ha : a ∈ ball w (-w.im/2) := by
    rw [mem_ball,dist_eq_norm]
    change ‖w + ((-w.im/4:ℝ):ℂ) - w‖ < _
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < -w.im/4)]
    linarith
  have na : a-w ≠ 0 := by
    change w + ((-w.im/4:ℝ):ℂ) - w ≠ 0
    rw [add_sub_cancel_left]
    exact_mod_cast (by linarith : -w.im/4 ≠ 0)
  let c : ℂ := -(1/(Real.pi:ℂ))
  refine ⟨(rayVelocity μ a-rayVelocity μ w)/(a-w) - c*(a-w)*upperJ μ w a,?_⟩
  filter_upwards [ball_mem_nhds w (show 0 < -w.im/2 by linarith)] with v hv
  let f (u z : ℂ) := μ z * normalizedKernel u z
  let g (u z : ℂ) := μ z / ((z-w)^2 * (z-u))
  have e (z : ℂ) (hz : z ∈ Collar.halfPlane) :
      f v z = f w z + ((v-w)/(a-w))*(f a z-f w z) +
        (v-w)^2*g v z - ((v-w)*(a-w))*g a z := by
    have im : 0 < z.im := hz
    have z0 : z ≠ 0 := by intro e; rw [e,Complex.zero_im] at im; exact lt_irrefl _ im
    have z1 : z-1 ≠ 0 := by
      intro e
      have t := sub_eq_zero.mp e
      rw [t,Complex.one_im] at im
      exact lt_irrefl _ im
    have zw : z-w ≠ 0 := near_ne hw (mem_ball_self (by linarith)) hz
    have zv : z-v ≠ 0 := near_ne hw hv hz
    have za : z-a ≠ 0 := near_ne hw ha hz
    simp only [f,g,normalizedKernel]
    field_simp [z0,z1,zw,zv,za,na]
    ring
  let ν := volume.restrict Collar.halfPlane
  have i (u : ℂ) : Integrable (f u) ν := (normalizedKernel_integrable_all μ u).integrableOn
  have j (u : ℂ) (hu : u ∈ ball w (-w.im/2)) : Integrable (g u) ν := J_integrable μ hw hu
  have eq : (∫ z, f v z ∂ν) = ∫ z, f w z + ((v-w)/(a-w))*(f a z-f w z) +
        (v-w)^2*g v z - ((v-w)*(a-w))*g a z ∂ν := by
    apply integral_congr_ae
    exact (ae_restrict_mem (isOpen_lt continuous_const Complex.continuous_im).measurableSet).mono e
  have i1 : Integrable (fun z => (v-w)/(a-w)*(f a z-f w z)) ν :=
    ((i a).sub (i w)).const_mul _
  have i2 : Integrable (fun z => (v-w)^2*g v z) ν := (j v hv).const_mul _
  have i3 : Integrable (fun z => (v-w)*(a-w)*g a z) ν := (j a ha).const_mul _
  have i4 : Integrable (fun z => f w z + (v-w)/(a-w)*(f a z-f w z)) ν := (i w).add i1
  have i5 : Integrable (fun z => f w z + (v-w)/(a-w)*(f a z-f w z) + (v-w)^2*g v z) ν :=
    i4.add i2
  rw [integral_sub i5 i3,integral_add i4 i2,integral_add (i w) i1,
    integral_const_mul,integral_sub (i a) (i w),integral_const_mul,integral_const_mul] at eq
  rw [upperVelocity μ zero v,upperVelocity μ zero a,upperVelocity μ zero w]
  change c*(∫ z, f v z ∂ν) = c*(∫ z, f w z ∂ν) +
    ( (c*(∫ z, f a z ∂ν)-c*(∫ z, f w z ∂ν))/(a-w) -
      c*(a-w)*(∫ z, g a z ∂ν))*(v-w) -
        (1/(Real.pi:ℂ))*((v-w)^2*(∫ z, g v z ∂ν))
  rw [eq]
  dsimp [c]
  field_simp [na]
  ring

/-- The derivative of the normalized Schwarzian on the upper-half-plane
coefficient model has the fourth-order Cauchy kernel. -/
theorem velocity_third (μ : Coeff) (zero : ∀ᵐ z : ℂ, z ∉ Collar.halfPlane → μ z = 0)
    {w : ℂ} (hw : w.im < 0) :
    iteratedDeriv 3 (rayVelocity μ) w =
      -(6/(Real.pi:ℂ)) * ∫ z in Collar.halfPlane, μ z / (z-w)^4 := by
  obtain ⟨b,e⟩ := velocity_local μ zero hw
  have Jhol : AnalyticAt ℂ (upperJ μ w) w := by
    have dh : DifferentiableOn ℂ (upperJ μ w) (ball w (-w.im/2)) :=
      fun v hv => (upperJ_derivative μ hw hv).differentiableAt.differentiableWithinAt
    exact dh.analyticAt (ball_mem_nhds w (by linarith))
  have dJ := (upperJ_derivative μ hw (mem_ball_self (by linarith))).deriv
  have e' : rayVelocity μ =ᶠ[𝓝 w] (fun v => rayVelocity μ w + b*(v-w) - (1/(Real.pi:ℂ))*((v-w)^2*upperJ μ w v)) := e
  rw [e'.iteratedDeriv_eq 3]
  let f (v : ℂ) := rayVelocity μ w + b*(v-w)
  let g (v : ℂ) := (v-w)^2 * upperJ μ w v
  have cf : ContDiffAt ℂ 3 f w := by dsimp [f]; fun_prop
  have cg : ContDiffAt ℂ 3 g w := by
    exact (show ContDiffAt ℂ 3 (fun v : ℂ => (v-w)^2) w by fun_prop).mul Jhol.contDiffAt
  change iteratedDeriv 3 (f - fun v => (1/(Real.pi:ℂ))*g v) w = _
  have cgm : ContDiffAt ℂ 3 (fun v => (1/(Real.pi:ℂ))*g v) w := contDiffAt_const.mul cg
  rw [iteratedDeriv_sub cf cgm,iteratedDeriv_const_mul_field]
  have fzero : iteratedDeriv 3 f w = 0 := by
    change iteratedDeriv 3 (fun v => rayVelocity μ w + b*(v-w)) w = 0
    rw [iteratedDeriv_const_add (by norm_num),iteratedDeriv_const_mul_field]
    change b * iteratedDeriv 3 (fun v => id (v-w)) w = 0
    rw [iteratedDeriv_comp_sub_const]
    change b * iteratedDeriv 3 id (w-w) = _
    rw [iteratedDeriv_id]
    simp
  have gthree : iteratedDeriv 3 g w = 6*deriv (upperJ μ w) w := by
    change iteratedDeriv 3 ((fun v : ℂ => (v-w)^2)*upperJ μ w) w = _
    rw [iteratedDeriv_mul (by fun_prop) Jhol.contDiffAt]
    have powjet (k : ℕ) : iteratedDeriv k (fun v : ℂ => (v-w)^2) w =
        if k = 2 then 2 else 0 := by
      change iteratedDeriv k (fun v => (fun x : ℂ => x^2) (v-w)) w = _
      rw [iteratedDeriv_comp_sub_const k (fun x : ℂ => x^2) w]
      change iteratedDeriv k (fun x : ℂ => x^2) (w-w) = _
      rw [sub_self,iteratedDeriv_fun_pow_zero]
      simp
    simp only [powjet]
    norm_num [Finset.sum_range_succ,iteratedDeriv_one]
  rw [fzero,gthree,dJ]
  have eq : (∫ z in Collar.halfPlane, μ z / ((z-w)^2*(z-w)^2)) =
      ∫ z in Collar.halfPlane, μ z / (z-w)^4 := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by change μ z / ((z-w)^2*(z-w)^2) = _; rw [← pow_add])
  rw [eq]
  ring

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

open Quasiconformal.Tensor
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

/-- The complete first variation of the point evaluation of the Bers
Schwarzian, expressed as a pairing on the universal covering plane. -/
theorem bers_pairing_cover (η : tensors M.X) (w : ℂ) (hw : w.im < 0) :
    fderiv ℂ (fun v : tensors M.X => H.bers v w) 0 η =
      -(6/(Real.pi:ℂ)) *
        ∫ z in Collar.halfPlane, H.parameters.lift η z / (z-w)^4 := by
  rw [H.bers_derivative η w hw]
  exact velocity_third (H.parameters.lift η) (H.parameters.lift_matches η).1 hw

end HyperbolicMotionData
end Teichmuller.Gardiner
end
