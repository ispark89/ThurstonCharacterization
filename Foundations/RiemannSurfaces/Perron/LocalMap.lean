/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.GreenLimit
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Foundations.RiemannSurfaces.Perron.Glue
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {u : ℕ → X → ℝ}

variable {G : ℂ → ℝ} {c : ℂ} {R : ℝ}

lemma local_factor (d : HarmonicOnNhd G (ball c R)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c R) ∧
      ∀ z ∈ ball c R, ‖F z‖ = Real.exp (-G z) := by
  obtain ⟨H,a,e⟩ := d.exists_analyticOnNhd_ball_re_eq
  refine ⟨Complex.exp ∘ (-H),fun z hz => (a z hz).neg.cexp,?_⟩
  intro z hz
  simp only [Function.comp_apply,Pi.neg_apply,Complex.norm_exp,neg_re,
    show (H z).re = G z from e hz]

theorem pole_map (p : 0 < R) (d : HarmonicOnNhd (G + pole 0) (ball 0 R)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧ F 0 = 0 ∧
      ‖deriv F 0‖ = Real.exp (-G 0) ∧ (∃ V ∈ 𝓝 (0 : ℂ), InjOn F V) ∧
      map F (𝓝 0) = 𝓝 0 ∧ ∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → ‖F z‖ = Real.exp (-G z) := by
  obtain ⟨H,a,e⟩ := local_factor d
  let F (z : ℂ) := z * H z
  have analytic : AnalyticOnNhd ℂ F (ball 0 R) :=
    fun z hz => analyticAt_id.mul (a z hz)
  have m := mem_ball_self (x := (0:ℂ)) p
  have zero : F 0 = 0 := by simp [F]
  have der : deriv F 0 = H 0 := by
    simpa [F,Pi.mul_def] using ((hasDerivAt_id' (0:ℂ)).mul
      (a 0 m).differentiableAt.hasDerivAt).deriv
  have normD : ‖deriv F 0‖ = Real.exp (-G 0) := by rw [der,e _ m]; simp [pole]
  have n := norm_pos_iff.mp (normD.symm ▸ Real.exp_pos (-G 0) : 0 < ‖deriv F 0‖)
  have t := (analytic 0 m).hasStrictDerivAt
  refine ⟨F,analytic,zero,normD,?_,by rw [t.map_nhds_eq n,zero],?_⟩
  · let J := t.localInverse F (deriv F 0) 0 n
    refine ⟨{z | J (F z) = z},t.eventually_left_inverse n,?_⟩
    intro x hx y hy h
    exact (show J (F x) = x from hx).symm.trans ((congrArg J h).trans hy)
  intro z hz nz
  change ‖z * H z‖ = _
  rw [norm_mul,e _ hz,Pi.add_apply,pole,sub_zero,neg_add,Real.exp_add,
    Real.exp_neg (Real.log _),Real.exp_log (norm_pos_iff.mpr nz)]
  field_simp

lemma rotation {f g : ℂ → ℂ} (a : AnalyticAt ℂ f c) (b : AnalyticAt ℂ g c)
    (n : g c ≠ 0) (h : ∀ᶠ z in 𝓝 c, ‖f z‖ = ‖g z‖) :
    ∃! ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ᶠ z in 𝓝 c, f z = ξ * g z := by
  have d := a.div b n
  have q : ∀ᶠ z in 𝓝 c, ‖(f/g) z‖ = 1 := by
    filter_upwards [h,b.continuousAt.eventually_ne n] with z hz nz
    rw [Pi.div_apply,norm_div,hz,div_self (norm_ne_zero_iff.mpr nz)]
  have l : IsLocalMax (norm ∘ (f/g)) c := by
    filter_upwards [q] with z hz
    exact le_of_eq (hz.trans q.self_of_nhds.symm)
  have v := Complex.eventually_eq_of_isLocalMax_norm
    (d.eventually_analyticAt.mono (fun _ t => t.differentiableAt)) l
  refine ⟨(f/g) c,⟨q.self_of_nhds,?_⟩,?_⟩
  · filter_upwards [v,b.continuousAt.eventually_ne n] with z hz nz
    exact (div_eq_iff nz).mp hz
  intro w hw
  exact ((div_eq_iff n).mpr hw.2.self_of_nhds).symm
