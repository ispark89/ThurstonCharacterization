/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.HyperbolicMotion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
open Set Filter Topology Metric MeasureTheory Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
open Quasiconformal.AhlforsBers (actualSolution actualLocalized actualLocalized_tendsto
  motionClosure motionClosure_compact cutoff_mem_motionRange cutoffDisk
  analyticAt_of_bounded_pointwise_limit fderiv_apply_tendsto_of_bounded_pointwise_limit
  iteratedFDeriv_bound)
open Surface.Beltrami

/-- Joint compact bounds in the spatial variable, with no restriction on
the support of the coefficient. -/
theorem actualSolution_compact_bound {k : ℝ} (kp : 0 < k) (kl : k < 1)
    {K : Set ℂ} (cp : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (μ : Coeff), ‖μ‖ ≤ k → ∀ z ∈ K, ‖actualSolution μ z‖ ≤ B := by
  have comp := (motionClosure_compact kp.le kl).prod cp
  obtain ⟨B,b⟩ := comp.exists_bound_of_continuousOn
    (show ContinuousOn (fun p : C(ℂ,ℂ) × ℂ => p.1 p.2) _ from
      (continuous_fst.eval continuous_snd).continuousOn)
  refine ⟨max B 0,le_max_right _ _,fun μ hm z hz => ?_⟩
  let ν : Disk := ⟨μ,mem_ball_zero_iff.mpr (hm.trans_lt kl)⟩
  have bounds (n : ℕ) : ‖actualLocalized n μ z‖ ≤ max B 0 :=
    (b ((planeSolution (cutoffDisk n ν)).toContinuousMap,z)
      ⟨subset_closure (cutoff_mem_motionRange kp kl n ν hm),hz⟩).trans (le_max_left _ _)
  exact le_of_tendsto ((actualLocalized_tendsto μ (hm.trans_lt kl) z).norm)
    (Eventually.of_forall bounds)

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

theorem motion_compact_bound {k : ℝ} (kp : 0 < k) (kl : k < 1)
    {K : Set ℂ} (cp : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : tensors M.X), ‖v‖ ≤ k → ∀ z ∈ K, ‖H.motion v z‖ ≤ B := by
  obtain ⟨B,b,h⟩ := actualSolution_compact_bound kp kl cp
  exact ⟨B,b,fun v hv => h (H.parameters.lift v) ((H.parameters.lift_contracts v).trans hv)⟩

theorem motion_space_analytic (v : tensors M.X) (small : ‖v‖ < 1) :
    AnalyticOnNhd ℂ (H.motion v) {z : ℂ | z.im < 0} :=
  (H.motion_lower v small).analyticOnNhd (isOpen_lt Complex.continuous_im continuous_const)

/-- Analytic dependence of all spatial jets on the Beltrami parameter.
Difference quotients in the spatial variable are bounded uniformly
on a smaller ball by the Schwarz estimate. -/
theorem motion_jet_analytic (n : ℕ) (η : tensors M.X) (small : ‖η‖ < 1)
    (z : ℂ) (hz : z.im < 0) :
    AnalyticAt ℂ (fun v : tensors M.X => iteratedDeriv n (H.motion v) z) η := by
  induction n generalizing η z with
  | zero => simpa using H.motion_analytic η small z
  | succ n ih =>
    let k := (1+‖η‖)/2
    let R := k-‖η‖
    have kp : 0 < k := by dsimp [k]; positivity
    have kl : k < 1 := by change (1+‖η‖)/2 < 1; linarith
    have rp : 0 < R := by change 0 < (1+‖η‖)/2 - ‖η‖; linarith
    have sub (v : tensors M.X) (hv : v ∈ ball η R) : ‖v‖ ≤ k := by
      have e := norm_sub_norm_le v η
      have a := mem_ball.mp hv
      rw [dist_eq_norm] at a
      change ‖v-η‖ < k-‖η‖ at a
      linarith
    obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)
    have sp : 0 < r/2 := half_pos hr
    let s := r/2
    obtain ⟨B,b,hB⟩ := H.motion_compact_bound kp kl (isCompact_closedBall z r)
    let δ := r/(4*(n+1):ℝ)
    have dp : 0 < δ := by dsimp [δ]; positivity
    have bd (v : tensors M.X) (hv : v ∈ ball η R) (w : ℂ) (hw : w ∈ ball z s) :
        ‖iteratedDeriv n (H.motion v) w‖ ≤ B * (2/δ)^n := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      apply iteratedFDeriv_bound ((H.motion_space_analytic v ((sub v hv).trans_lt kl)).mono inc)
        (fun y hy => hB v (sub v hv) y (ball_subset_closedBall hy)) dp n w
      have a : dist w z < r/2 := mem_ball.mp hw
      have m : (n:ℝ)*δ ≤ r/4 := by
        dsimp [δ]
        have nn : 0 < 4*((n:ℝ)+1) := by positivity
        rw [← mul_div_assoc,div_le_iff₀ nn]
        nlinarith
      linarith
    let t (j : ℕ) : ℂ := ((s / ((j:ℝ)+2) : ℝ):ℂ)
    have tn (j : ℕ) : t j ≠ 0 := by
      dsimp [t]; exact_mod_cast (div_pos sp (by positivity : (0:ℝ) < (j:ℝ)+2)).ne'
    have tm (j : ℕ) : z + t j ∈ ball z s := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      dsimp [t]
      change ‖((s / ((j:ℝ)+2):ℝ):ℂ)‖ < s
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos (show 0 < s from sp) (by positivity))]
      exact (div_lt_iff₀ (by positivity : (0:ℝ) < (j:ℝ)+2)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j,show 0 < s from sp])
    have tlim : Tendsto t atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,Eventually.of_forall tn⟩
      apply (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
      apply tendsto_const_nhds.div_atTop
      exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    let F (j : ℕ) (v : tensors M.X) :=
      (iteratedDeriv n (H.motion v) (z+t j) - iteratedDeriv n (H.motion v) z)/(t j)
    have an (j : ℕ) (v : tensors M.X) (hv : v ∈ ball η R) : AnalyticAt ℂ (F j) v :=
      ((ih v ((sub v hv).trans_lt kl) _ (inc (ball_subset_ball (by dsimp [s]; linarith) (tm j)))).sub
        (ih v ((sub v hv).trans_lt kl) z hz)).div_const
    have hbound (v : tensors M.X) (hv : v ∈ ball η R) :
        MapsTo (iteratedDeriv n (H.motion v)) (ball z s)
          (closedBall (iteratedDeriv n (H.motion v) z) (2*(B*(2/δ)^n))) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      linarith [norm_sub_le (iteratedDeriv n (H.motion v) w) (iteratedDeriv n (H.motion v) z),
        bd v hv w hw,bd v hv z (mem_ball_self sp)]
    have jet (v : tensors M.X) (hv : v ∈ ball η R) (m : ℕ) :
        AnalyticOnNhd ℂ (iteratedDeriv m (H.motion v)) {z : ℂ | z.im < 0} := by
      induction m with
      | zero => simpa using H.motion_space_analytic v ((sub v hv).trans_lt kl)
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have da (v : tensors M.X) (hv : v ∈ ball η R) :
        DifferentiableOn ℂ (iteratedDeriv n (H.motion v)) (ball z s) :=
      (jet v hv n).differentiableOn.mono
        ((ball_subset_ball (by dsimp [s]; linarith)).trans inc)
    apply analyticAt_of_bounded_pointwise_limit rp
      (show 0 ≤ 2*(B*(2/δ)^n)/s by positivity) an
    · intro j v hv
      have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (da v hv) (hbound v hv) (tm j)
      rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at h
      change ‖(iteratedDeriv n (H.motion v) (z+t j) - iteratedDeriv n (H.motion v) z)/t j‖ ≤ _
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (tn j))]
      exact h
    · intro v hv
      have d := ((da v hv).differentiableAt (ball_mem_nhds z sp)).hasDerivAt
      have lim := d.tendsto_slope_zero.comp tlim
      simpa only [Function.comp_def,F,smul_eq_mul,div_eq_mul_inv,mul_comm,iteratedDeriv_succ] using lim

set_option maxHeartbeats 800000 in
/-- The parameter derivative commutes with every spatial jet at the
undeformed structure. Both limits use the same difference quotients,
which are uniformly bounded on each closed disk in the lower half-plane. -/
theorem motion_velocity_jet (n : ℕ) (η : tensors M.X) (z : ℂ) (hz : z.im < 0) :
    AnalyticAt ℂ (rayVelocity (H.parameters.lift η)) z ∧
    fderiv ℂ (fun v : tensors M.X => iteratedDeriv n (H.motion v) z) 0 η =
      iteratedDeriv n (rayVelocity (H.parameters.lift η)) z := by
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)
  obtain ⟨B,b,hB⟩ := H.motion_compact_bound (k := 1/2) (by norm_num) (by norm_num)
    (isCompact_closedBall z r)
  let R := 1/(2*(‖η‖+1))
  have Rpos : 0 < R := by dsimp [R]; positivity
  have small (a : ℂ) (ha : a ∈ ball (0:ℂ) R) : ‖a • η‖ ≤ 1/2 := by
    rw [norm_smul]
    have e := mem_ball_zero_iff.mp ha
    have m := mul_le_mul_of_nonneg_right e.le (norm_nonneg η)
    have b : R * ‖η‖ ≤ 1/2 := by
      change 1 / (2*(‖η‖+1)) * ‖η‖ ≤ 1/2
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*(‖η‖+1))]
      ring_nf
      linarith
    exact m.trans b
  let t (j : ℕ) : ℂ := ((R / ((j:ℝ)+2):ℝ):ℂ)
  have tn (j : ℕ) : t j ≠ 0 := by
    change ((R / ((j:ℝ)+2):ℝ):ℂ) ≠ 0
    exact_mod_cast (div_pos Rpos (by positivity : (0:ℝ) < (j:ℝ)+2)).ne'
  have tm (j : ℕ) : t j ∈ ball (0:ℂ) R := by
    rw [mem_ball_zero_iff]
    change ‖((R / ((j:ℝ)+2):ℝ):ℂ)‖ < R
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos Rpos (by positivity))]
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < (j:ℝ)+2)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  have tlim : Tendsto t atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall tn⟩
    apply (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  let F (j : ℕ) (w : ℂ) := (H.motion (t j • η) w - H.motion 0 w) / t j
  have a (j : ℕ) : AnalyticOnNhd ℂ (F j) (ball z r) := by
    intro w hw
    exact (((H.motion_space_analytic _ ((small _ (tm j)).trans_lt (by norm_num))) w (inc hw)).sub
      ((H.motion_space_analytic 0 (by simp)) w (inc hw))).div_const
  have bnd (j : ℕ) (w : ℂ) (hw : w ∈ ball z r) : ‖F j w‖ ≤ 2*B/R := by
    let g (u : ℂ) := H.motion (u • η) w
    have d : DifferentiableOn ℂ g (ball 0 R) := by
      intro u hu
      exact ((H.motion_analytic (u • η) ((small u hu).trans_lt (by norm_num)) w).differentiableAt.comp
        u (differentiableAt_id.smul_const η)).differentiableWithinAt
    have maps : MapsTo g (ball 0 R) (closedBall (g 0) (2*B)) := by
      intro u hu
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        have c := hB (u • η) (small u hu) w (ball_subset_closedBall hw)
        have d := hB ((0:ℂ) • η) (small 0 (mem_ball_self Rpos)) w (ball_subset_closedBall hw)
        change ‖g u‖ ≤ B at c
        change ‖g 0‖ ≤ B at d
        linarith)
    have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball d maps (tm j)
    rw [dist_eq_norm,dist_zero_right] at e
    change ‖H.motion (t j • η) w - H.motion ((0:ℂ) • η) w‖ ≤ _ at e
    rw [zero_smul] at e
    change ‖(H.motion (t j • η) w - H.motion 0 w)/t j‖ ≤ _
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (tn j))]
    exact e
  have parameter (m : ℕ) (w : ℂ) (hw : w.im < 0) :
      Tendsto (fun j => (iteratedDeriv m (H.motion (t j • η)) w -
        iteratedDeriv m (H.motion 0) w)/t j) atTop
        (𝓝 (fderiv ℂ (fun v : tensors M.X => iteratedDeriv m (H.motion v) w) 0 η)) := by
    have d := ((H.motion_jet_analytic m (0:tensors M.X) (by simp) w hw).differentiableAt.hasFDerivAt)
    have l : HasDerivAt (fun u : ℂ => iteratedDeriv m (H.motion (u • η)) w)
        (fderiv ℂ (fun v : tensors M.X => iteratedDeriv m (H.motion v) w) 0 η) 0 := by
      have d' : HasFDerivAt (fun v : tensors M.X => iteratedDeriv m (H.motion v) w)
          (fderiv ℂ (fun v : tensors M.X => iteratedDeriv m (H.motion v) w) 0)
          ((0:ℂ) • η) := by simpa using d
      simpa only [Function.comp_def,id_eq,one_smul] using
        d'.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℂ)).smul_const η)
    apply (l.tendsto_slope_zero.comp tlim).congr'
    apply Eventually.of_forall
    intro j
    simp only [Function.comp_def,zero_add,zero_smul,smul_eq_mul,div_eq_mul_inv]
    ring
  have lim (w : ℂ) (hw : w ∈ ball z r) :
      Tendsto (fun j => F j w) atTop (𝓝 (rayVelocity (H.parameters.lift η) w)) := by
    simpa only [F,iteratedDeriv_zero,H.motion_derivative] using parameter 0 w (inc hw)
  obtain ⟨p,hp,pl⟩ := Quasiconformal.AhlforsBers.exists_powerSeries_of_bounded_pointwise_limit
    rp (show 0 ≤ 2*B/R by positivity) a bnd lim
  have eq (j : ℕ) :
      iteratedDeriv n (F j) z =
        (iteratedDeriv n (H.motion (t j • η)) z - iteratedDeriv n (H.motion 0) z)/t j := by
    change iteratedDeriv n ((H.motion (t j • η) - H.motion 0) · / t j) z = _
    rw [iteratedDeriv_div_const,iteratedDeriv_sub]
    · exact ((H.motion_space_analytic _ ((small _ (tm j)).trans_lt (by norm_num))) z hz).contDiffAt
    · exact ((H.motion_space_analytic 0 (by simp)) z hz).contDiffAt
  refine ⟨⟨p,hp⟩,?_⟩
  have p_lim := (pl n (fun _ => (1:ℂ))).const_smul n.factorial
  obtain ⟨ρ,hρ⟩ := hp
  have target := hρ.factorial_smul (1:ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at target
  rw [target] at p_lim
  have p_lim' : Tendsto (fun j => iteratedDeriv n (F j) z) atTop
      (𝓝 (iteratedDeriv n (rayVelocity (H.parameters.lift η)) z)) := by
    apply p_lim.congr'
    apply Eventually.of_forall
    intro j
    simp only [Quasiconformal.AhlforsBers.taylorCoefficient,smul_apply,
      nsmul_eq_mul,smul_eq_mul,← iteratedDeriv_eq_iteratedFDeriv]
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),one_mul]
  exact tendsto_nhds_unique (parameter n z hz) (p_lim'.congr' (Eventually.of_forall eq))

theorem motion_jet_derivative (n : ℕ) (η : tensors M.X) (z : ℂ) (hz : z.im < 0) :
    fderiv ℂ (fun v : tensors M.X => iteratedDeriv n (H.motion v) z) 0 η =
      iteratedDeriv n (rayVelocity (H.parameters.lift η)) z :=
  (H.motion_velocity_jet n η z hz).2

theorem velocity_analytic (η : tensors M.X) (z : ℂ) (hz : z.im < 0) :
    AnalyticAt ℂ (rayVelocity (H.parameters.lift η)) z :=
  (H.motion_velocity_jet 0 η z hz).1

/-- The Schwarzian of the conformal restriction of the normalized motion
on the lower half-plane. -/
def bers (η : tensors M.X) (z : ℂ) : ℂ :=
  iteratedDeriv 3 (H.motion η) z / deriv (H.motion η) z -
    (3/2:ℂ) * (iteratedDeriv 2 (H.motion η) z / deriv (H.motion η) z)^2

theorem bers_analytic (η : tensors M.X) (small : ‖η‖ < 1) (z : ℂ) (hz : z.im < 0) :
    AnalyticAt ℂ (fun v : tensors M.X => H.bers v z) η := by
  have a := H.motion_jet_analytic 1 η small z hz
  have da : AnalyticAt ℂ (fun v : tensors M.X => deriv (H.motion v) z) η := by
    simpa only [iteratedDeriv_one] using a
  have nz := H.motion_lower_deriv_ne η small hz
  exact ((H.motion_jet_analytic 3 η small z hz).div da nz).sub
    (analyticAt_const.mul (((H.motion_jet_analytic 2 η small z hz).div da nz).pow 2))

theorem motion_zero : H.motion 0 = id := by
  funext z
  unfold motion
  rw [H.parameters.lift.map_zero,Quasiconformal.AhlforsBers.actualSolution,
    Quasiconformal.AhlforsBers.zero_solution_map]
  simp [Thurston.Sphere.affine]

/-- At the original structure the Schwarzian derivative linearizes
to the third spatial derivative of the normalized Cauchy velocity. -/
theorem bers_derivative (η : tensors M.X) (z : ℂ) (hz : z.im < 0) :
    fderiv ℂ (fun v : tensors M.X => H.bers v z) 0 η =
      iteratedDeriv 3 (rayVelocity (H.parameters.lift η)) z := by
  let g (n : ℕ) (v : tensors M.X) := iteratedDeriv n (H.motion v) z
  let j (n : ℕ) (t : ℂ) := g n (t • η)
  let V (n : ℕ) := iteratedDeriv n (rayVelocity (H.parameters.lift η)) z
  have d (n : ℕ) : HasDerivAt (j n) (V n) 0 := by
    have df : HasFDerivAt (g n) (fderiv ℂ (g n) 0) ((0:ℂ) • η) := by
      simpa only [zero_smul] using
        (H.motion_jet_analytic n (0:tensors M.X) (by simp) z hz).differentiableAt.hasFDerivAt
    have e := df.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℂ)).smul_const η)
    simpa only [j,Function.comp_def,id_eq,one_smul,g,V,H.motion_jet_derivative n η z hz] using e
  have e (n : ℕ) : j n 0 = if n = 0 then z else if n = 1 then 1 else 0 := by
    simp only [j,g,zero_smul,H.motion_zero,iteratedDeriv_id]
  have j1 : j 1 0 = 1 := by simpa using e 1
  have j2 : j 2 0 = 0 := by simpa using e 2
  have j3 : j 3 0 = 0 := by simpa using e 3
  have nz : j 1 0 ≠ 0 := by simp [j1]
  have h := ((d 3).div (d 1) nz).sub
    ((((d 2).div (d 1) nz).pow 2).const_mul (3/2:ℂ))
  have h' : HasDerivAt (fun t : ℂ => H.bers (t • η) z) (V 3) 0 := by
    have e : (j 3 / j 1 - fun y => (3/2:ℂ) * ((j 2 / j 1) y)^2) =
        (fun t : ℂ => H.bers (t • η) z) := by
      funext t
      simp only [Pi.sub_apply,Pi.div_apply,j,g,bers,iteratedDeriv_one]
    convert h using 1
    · exact e.symm
    · simp only [j1,j2,j3,mul_one,zero_mul,sub_zero,one_pow,div_one,
        pow_one,mul_zero,Pi.div_apply,Nat.reduceSub]

  have b : HasFDerivAt (fun v : tensors M.X => H.bers v z)
      (fderiv ℂ (fun v : tensors M.X => H.bers v z) 0) ((0:ℂ) • η) := by
    simpa only [zero_smul] using (H.bers_analytic (0:tensors M.X) (by simp) z hz).differentiableAt.hasFDerivAt
  have hh := b.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℂ)).smul_const η)
  have hh' : HasDerivAt (fun t : ℂ => H.bers (t • η) z)
      (fderiv ℂ (fun v : tensors M.X => H.bers v z) 0 η) 0 := by
    simpa only [Function.comp_def,id_eq,one_smul] using hh
  exact hh'.unique h'

end HyperbolicMotionData
end Teichmuller.Gardiner
end
