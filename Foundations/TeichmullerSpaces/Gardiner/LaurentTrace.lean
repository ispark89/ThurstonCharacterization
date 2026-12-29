/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothIsotopyExtension
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Approximation of a C¹ trace on the unit circle by Laurent polynomials

Approximate the angular derivative in the uniform norm by a finite Fourier
sum. All nonconstant modes have Laurent primitives. The constant mode is
bounded by the approximation error since the initial trace is periodic.
-/

@[expose] public section
open Set Metric Complex Filter Topology
open scoped Real NNReal
noncomputable section
namespace Teichmuller.Gardiner
namespace LaurentTrace

private abbrev Angle := AddCircle (2 * π)

private def loop (θ : ℝ) : ℂ := exp (θ * I)

private lemma loop_mem (θ : ℝ) : loop θ ∈ sphere (0 : ℂ) 1 := by
  simp [loop]

private lemma loop_zero : loop 0 = 1 := by simp [loop]

private lemma loop_period : loop (2 * π) = 1 := by
  simp only [loop,ofReal_mul,ofReal_ofNat,exp_two_pi_mul_I]

private lemma loop_arg {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : loop z.arg = z := by
  have n : ‖z‖ = 1 := by simpa [mem_sphere,dist_zero_right] using hz
  simpa [loop,n] using norm_mul_exp_arg_mul_I z

private lemma loop_deriv (θ : ℝ) : HasDerivAt loop (I * loop θ) θ := by
  have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp
  simpa [loop,mul_comm I] using! (d.mul_const I).cexp

private lemma angle_loop (θ : ℝ) : (AddCircle.toCircle (θ : Angle) : ℂ) = loop θ := by
  rw [AddCircle.toCircle_apply_mk, div_self (show 2 * π ≠ 0 by positivity),
    one_mul,Circle.coe_exp]
  rfl

private def HasPrimitive (q : C(Angle,ℂ)) : Prop :=
  ∃ (p : ℂ → ℂ) (c : ℂ), (∀ z ≠ 0, AnalyticAt ℂ p z) ∧
    ∀ θ : ℝ, HasDerivAt (p ∘ loop) (q θ - c) θ

private lemma mode_primitive (n : ℤ) : HasPrimitive (AddCircle.fourier n) := by
  by_cases h : n = 0
  · subst n
    refine ⟨fun _ => 0,1,fun _ _ => analyticAt_const,?_⟩
    intro θ
    rw [AddCircle.fourier_zero,sub_self]
    exact hasDerivAt_const θ 0
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h
  let p (z : ℂ) := z ^ n / ((n : ℂ) * I)
  refine ⟨p,0,?_,?_⟩
  · intro z hz
    exact (analyticAt_id.fun_zpow (n := n) hz).div analyticAt_const (mul_ne_zero hn I_ne_zero)
  intro θ
  rw [AddCircle.fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow,angle_loop,sub_zero]
  have nz : loop θ ≠ 0 := exp_ne_zero _
  have d := ((hasDerivAt_zpow n (loop θ) (Or.inl nz)).div_const ((n : ℂ)*I)).comp θ
    (loop_deriv θ)
  have eq : ((n : ℂ) * loop θ ^ (n-1) / ((n : ℂ)*I)) * (I * loop θ) = loop θ ^ n := by
    rw [zpow_sub₀ nz,zpow_one]
    field_simp [I_ne_zero]
  rw [eq] at d
  exact d

private lemma sum_primitive {q : C(Angle,ℂ)}
    (hq : q ∈ Submodule.span ℂ (range (@AddCircle.fourier (2*π)))) : HasPrimitive q := by
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨n,rfl⟩ := h
    exact mode_primitive n
  | zero =>
    refine ⟨fun _ => 0,0,fun _ _ => analyticAt_const,?_⟩
    intro θ
    simpa using! hasDerivAt_const θ (0 : ℂ)
  | add u v _ _ hu hv =>
    obtain ⟨p,c,pa,pd⟩ := hu
    obtain ⟨r,b,ra,rd⟩ := hv
    refine ⟨fun z => p z + r z,c+b,fun z hz => (pa z hz).fun_add (ra z hz),?_⟩
    intro θ
    rw [add_apply, add_sub_add_comm]
    exact (pd θ).add (rd θ)
  | smul a u _ hu =>
    obtain ⟨p,c,pa,pd⟩ := hu
    refine ⟨fun z => a * p z,a*c,fun z hz => analyticAt_const.fun_mul (pa z hz),?_⟩
    intro θ
    rw [smul_apply,smul_eq_mul,← mul_sub]
    exact (pd θ).const_mul a

private def angular (F : ℂ → ℂ) (z : ℂ) := fderiv ℝ F z (I * z)

private lemma angular_deriv {F : ℂ → ℂ} {θ : ℝ}
    (h : DifferentiableAt ℝ F (loop θ)) : HasDerivAt (F ∘ loop) (angular F (loop θ)) θ :=
  h.hasFDerivAt.comp_hasDerivAt θ (loop_deriv θ)

private lemma approximate_angular (F : ℂ → ℂ)
    (hF : ∀ z ∈ sphere (0 : ℂ) 1, ContDiffAt ℝ 1 F z) {δ : ℝ} (hd : 0 < δ) :
    ∃ (p : ℂ → ℂ) (c : ℂ), (∀ z ≠ 0, AnalyticAt ℂ p z) ∧ p 1 = F 1 ∧
      ∀ θ, ‖angular p (loop θ) - angular F (loop θ) + c‖ < δ := by
  let u (y : Angle) := (AddCircle.toCircle y : ℂ)
  have uc : Continuous u := continuous_subtypeVal.comp AddCircle.continuous_toCircle
  have um (y : Angle) : u y ∈ sphere (0 : ℂ) 1 := by simp [u]
  let G : C(Angle,ℂ) := {
    toFun := fun y => angular F (u y)
    continuous_toFun := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have h := ((hF _ (um y)).continuousAt_fderiv one_ne_zero).comp
        (f := u) uc.continuousAt
      exact h.clm_apply (continuousAt_const.mul uc.continuousAt) }
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  let S := Submodule.span ℂ (range (@AddCircle.fourier (2*π)))
  have dense : G ∈ closure (S : Set C(Angle,ℂ)) := by
    rw [← Submodule.topologicalClosure_coe,show S.topologicalClosure = ⊤ from
      AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨q,hq,hclose⟩ := Metric.mem_closure_iff.mp dense δ hd
  obtain ⟨p,c,ha,dp⟩ := sum_primitive hq
  let P (z : ℂ) := p z + (F 1 - p 1)
  have PA (z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ P z := (ha z hz).fun_add analyticAt_const
  refine ⟨P,c,PA,by unfold P; abel,?_⟩
  intro θ
  have np : loop θ ≠ 0 := exp_ne_zero _
  have dP : HasDerivAt (P ∘ loop) (q θ - c) θ := (dp θ).add_const _
  have eq := (angular_deriv (θ := θ)
    ((PA _ np).differentiableAt.restrictScalars ℝ)).unique dP
  rw [eq,sub_right_comm,sub_add_cancel]
  have ge : G θ = angular F (loop θ) := congrArg (angular F) (angle_loop θ)
  rw [← ge]
  rw [dist_comm,dist_eq_norm] at hclose
  exact ((q-G).norm_coe_le_norm θ).trans_lt hclose

private lemma angle_lipschitz {f : ℝ → ℂ} {v : ℝ → ℂ} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ θ, HasDerivAt f (v θ) θ) (b : ∀ θ, ‖v θ‖ < δ) (θ : ℝ) :
    ‖f θ - f 0‖ ≤ δ * |θ| := by
  have lip : LipschitzWith (⟨δ,hd.le⟩ : ℝ≥0) f := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t => (h t).differentiableAt) fun t => ?_
    rw [(h t).deriv]
    exact (b t).le
  have lt := lip.dist_le_mul θ 0
  rw [dist_eq_norm, Real.dist_eq, sub_zero] at lt
  exact lt

/-- The constant Fourier mode has size at most the uniform derivative error.
Apply the mean value estimate over one turn to the corrected difference. -/
private lemma constant_bound {f v : ℝ → ℂ} {δ : ℝ} {c : ℂ} (hd : 0 < δ)
    (h : ∀ θ, HasDerivAt f (v θ) θ) (per : f (2 * π) = f 0)
    (err : ∀ θ, ‖v θ + c‖ < δ) : ‖c‖ ≤ δ := by
  let g (θ : ℝ) := f θ + (θ : ℂ) * c
  have dg (θ : ℝ) : HasDerivAt g (v θ + c) θ := by
    have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp
    have dc := d.mul_const c
    rw [one_mul] at dc
    exact (h θ).add dc
  have e := angle_lipschitz hd dg err (2 * π)
  have hp : 0 < 2 * π := by positivity
  have eg : g (2 * π) - g 0 = ((2 * π : ℝ) : ℂ) * c := by
    unfold g
    rw [per,ofReal_zero,zero_mul,add_zero,add_sub_cancel_left]
  rw [eg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm δ] at e
  exact le_of_mul_le_mul_left e hp

end LaurentTrace
open LaurentTrace

/-- Uniform approximation in value and angular derivative on the unit circle.
The approximant is analytic on the punctured plane and interpolates at 1. -/
theorem laurent_trace_approximation_strong (F : ℂ → ℂ)
    (hF : ∀ z ∈ sphere (0 : ℂ) 1, ContDiffAt ℝ 1 F z) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℂ → ℂ, (∀ z ≠ 0, AnalyticAt ℂ p z) ∧ p 1 = F 1 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ‖p z - F z‖ < ε ∧
        ‖fderiv ℝ p z (I * z) - fderiv ℝ F z (I * z)‖ < ε := by
  let δ := ε / 10
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,c,ha,eq,err⟩ := approximate_angular F hF hd
  let f := (p ∘ loop) - (F ∘ loop)
  let v (θ : ℝ) := angular p (loop θ) - angular F (loop θ)
  have df (θ : ℝ) : HasDerivAt f (v θ) θ :=
    (angular_deriv ((ha (loop θ) (exp_ne_zero _)).differentiableAt.restrictScalars ℝ)).sub
      (angular_deriv ((hF _ (loop_mem θ)).differentiableAt one_ne_zero))
  have f0 : f 0 = 0 := by simp [f,loop_zero,eq]
  have per : f (2*π) = f 0 := by simp [f,loop_period,loop_zero]
  have hc := constant_bound hd df per err
  have bound (θ : ℝ) : ‖v θ‖ < 2 * δ := by
    have e : ‖v θ + c‖ < δ := err θ
    have b := norm_sub_le (v θ + c) c
    rw [add_sub_cancel_right] at b
    linarith
  refine ⟨p,ha,eq,?_⟩
  intro z hz
  have b := angle_lipschitz (mul_pos (by norm_num : (0 : ℝ) < 2) hd) df bound z.arg
  rw [f0,sub_zero] at b
  constructor
  · have e : f z.arg = p z - F z := by simp [f,loop_arg hz]
    rw [← e]
    apply b.trans_lt
    have hθ := (Complex.abs_arg_le_pi z).trans_lt Real.pi_lt_four
    have lt := mul_lt_mul_of_pos_left hθ (show 0 < 2 * δ from by positivity)
    exact lt.trans (by unfold δ; linarith)
  · have e : v z.arg = fderiv ℝ p z (I * z) - fderiv ℝ F z (I * z) := by
      simp [v,angular,loop_arg hz]
    rw [← e]
    exact (bound z.arg).trans (by unfold δ; linarith)

/-- A C¹ map near the unit circle has a holomorphic approximation to its
trace and its tangential derivative, with the same tolerance for both. -/
theorem laurent_trace_approximation (F : ℂ → ℂ)
    (hF : ∀ z ∈ sphere (0 : ℂ) 1, ContDiffAt ℝ 1 F z) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℂ → ℂ, ∀ z ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ p z ∧ ‖p z - F z‖ < ε ∧
      ‖fderiv ℝ p z (I * z) - fderiv ℝ F z (I * z)‖ < ε := by
  obtain ⟨p,ha,_,hp⟩ := laurent_trace_approximation_strong F hF he
  refine ⟨p,fun z hz => ⟨ha z ?_,hp z hz⟩⟩
  rintro rfl
  simp at hz

end Teichmuller.Gardiner
end
