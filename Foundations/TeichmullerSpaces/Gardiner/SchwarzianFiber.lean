/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersSubmersion
@[expose] public section
open Set Filter Topology Metric Function
noncomputable section
namespace Teichmuller.Gardiner

def lowerDomain := {z : ℂ | z.im < 0}

theorem lower_open : IsOpen lowerDomain := isOpen_lt Complex.continuous_im continuous_const

theorem lower_connected : IsPreconnected lowerDomain :=
  (convex_halfSpace_lt Complex.imLm.isLinear (0:ℝ)).isPreconnected

theorem lower_boundary {x : ℂ} (hx : x.im = 0) : x ∈ closure lowerDomain := by
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  refine ⟨x - ((ε/2:ℝ):ℂ)*Complex.I,?_,?_⟩
  · simp [lowerDomain,hx,ep]
  · rw [dist_eq_norm,sub_sub_cancel,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ε/2)]
    linarith

theorem affine_of_second_zero {g : ℂ → ℂ} {U : Set ℂ} (op : IsOpen U)
    (con : IsPreconnected U) (a : ℂ) (ha : a ∈ U)
    (hol : AnalyticOnNhd ℂ g U) (zero : ∀ z ∈ U, deriv (deriv g) z = 0) :
    ∃ b c : ℂ, ∀ z ∈ U, g z = b*z+c := by
  let b := deriv g a
  have dg (z : ℂ) (hz : z ∈ U) : deriv g z = b :=
    op.is_const_of_deriv_eq_zero con (fun t ht =>
      (hol t ht).deriv.differentiableAt.differentiableWithinAt) zero hz ha
  let h (z : ℂ) := g z - b*z
  have dh (z : ℂ) (hz : z ∈ U) : HasDerivAt h 0 z := by
    simpa [h,dg z hz] using (hol z hz).differentiableAt.hasDerivAt.fun_sub ((hasDerivAt_id z).const_mul b)
  refine ⟨b,h a,fun z hz => ?_⟩
  have eq : h z = h a := op.is_const_of_deriv_eq_zero con
    (fun t ht => (dh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (dh t ht).deriv) hz ha
  exact sub_eq_iff_eq_add'.mp eq

/-- The non-affine case of zero Schwarzian gives a fractional linear
relation on the whole lower half-plane, by analytic continuation. -/
theorem schwarzian_pole {f : ℂ → ℂ} (hol : AnalyticOnNhd ℂ f lowerDomain)
    (reg : ∀ z ∈ lowerDomain, deriv f z ≠ 0)
    (zero : ∀ z ∈ lowerDomain, iteratedDeriv 3 f z / deriv f z -
      (3/2:ℂ)*(iteratedDeriv 2 f z / deriv f z)^2 = 0)
    {a : ℂ} (ha : a ∈ lowerDomain) (hn : deriv (deriv f) a ≠ 0) :
    ∃ c b d : ℂ, ∀ z ∈ lowerDomain, (z-c)*f z = b*z+d := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    ((lower_open.eventually_mem ha).and ((hol a ha).deriv.deriv.continuousAt.eventually_ne hn))
  let U := ball a r
  have mem : a ∈ U := mem_ball_self hr
  have inc (z : ℂ) (hz : z ∈ U) : z ∈ lowerDomain := (sub hz).1
  have nz (z : ℂ) (hz : z ∈ U) : deriv (deriv f) z ≠ 0 := (sub hz).2
  let p (z : ℂ) := z + 2 * (deriv f z / deriv (deriv f) z)
  have dp (z : ℂ) (hz : z ∈ U) : HasDerivAt p 0 z := by
    have h := hol z (inc z hz)
    have e := zero z (inc z hz)
    simp only [show 3 = 2+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero] at e
    have n := reg z (inc z hz)
    have m := nz z hz
    have q := (hasDerivAt_id z).add (((h.deriv.differentiableAt.hasDerivAt).div
      h.deriv.deriv.differentiableAt.hasDerivAt m).const_mul 2)
    convert q using 1
    · rfl
    field_simp at e ⊢
    linear_combination e
  let c := p a
  have pc (z : ℂ) (hz : z ∈ U) : p z = c :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
      (fun t ht => (dp t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (dp t ht).deriv) hz mem
  let g (z : ℂ) := (z-c)*f z
  have hg : AnalyticOnNhd ℂ g lowerDomain :=
    fun z hz => (analyticAt_id.sub analyticAt_const).mul (hol z hz)
  have dg (z : ℂ) (hz : z ∈ lowerDomain) : deriv g z = f z + (z-c)*deriv f z := by
    simpa using (((hasDerivAt_id z).sub_const c).fun_mul (hol z hz).differentiableAt.hasDerivAt).deriv
  have dd (z : ℂ) (hz : z ∈ U) : deriv (deriv g) z = 0 := by
    have h := hol z (inc z hz)
    have eq : deriv g =ᶠ[𝓝 z] (fun t => f t + (t-c)*deriv f t) :=
      (lower_open.eventually_mem (inc z hz)).mono dg
    rw [eq.deriv_eq]
    have step := (h.differentiableAt.hasDerivAt.fun_add (((hasDerivAt_id z).sub_const c).fun_mul
      h.deriv.differentiableAt.hasDerivAt)).deriv
    simp only [id_eq] at step
    rw [step]
    rw [← pc z hz]
    dsimp [p]
    field_simp [nz z hz]
    ring
  obtain ⟨b,d,e⟩ := affine_of_second_zero isOpen_ball (convex_ball a r).isPreconnected a mem
    (fun z hz => hg z (inc z hz)) dd
  refine ⟨c,b,d,?_⟩
  have lin : AnalyticOnNhd ℂ (fun z => b*z+d) lowerDomain := fun _ _ => by fun_prop
  exact fun _ hz => hg.eqOn_of_preconnected_of_eventuallyEq lin lower_connected ha
    ((isOpen_ball.eventually_mem mem).mono e) hz

theorem normalized_schwarzian_zero (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hol : AnalyticOnNhd ℂ f lowerDomain)
    (reg : ∀ z ∈ lowerDomain, deriv f z ≠ 0)
    (zero : ∀ z ∈ lowerDomain, iteratedDeriv 3 f z / deriv f z -
      (3/2:ℂ)*(iteratedDeriv 2 f z / deriv f z)^2 = 0) :
    EqOn f id (closure lowerDomain) := by
  have dd (a : ℂ) (ha : a ∈ lowerDomain) : deriv (deriv f) a = 0 := by
    by_contra hn
    obtain ⟨c,b,d,eq⟩ := schwarzian_pole hol reg zero ha hn
    obtain ⟨R,rp,bd⟩ := ((isCompact_closedBall b 1).image f.symm.continuous).isBounded.exists_pos_norm_le
    let t := R + ‖c‖ + ‖d+c*b‖ + 1
    have tp : 0 < t := by unfold t; positivity
    let z : ℂ := -(t:ℂ)*Complex.I
    have hz : z ∈ lowerDomain := by simp [z,lowerDomain,tp]
    have zn : ‖z‖ = t := by simp [z,Real.norm_eq_abs,tp.le]
    have far : ‖d+c*b‖ < ‖z-c‖ := by
      have h := norm_sub_norm_le z c
      rw [zn] at h
      dsimp [t] at h
      linarith
    have prod : (z-c)*(f z-b) = d+c*b := by linear_combination eq z hz
    have m : f z ∈ closedBall b 1 := by
      rw [mem_closedBall,dist_eq_norm]
      rw [← prod,norm_mul] at far
      exact ((mul_lt_mul_iff_right₀ (show 0 < ‖z-c‖ by
        exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans_lt far)).mp
          (by simpa using far : ‖z-c‖ * ‖f z-b‖ < ‖z-c‖ * 1)).le
    have h := bd z ⟨f z,m,f.symm_apply_apply z⟩
    rw [zn] at h
    dsimp [t] at h
    linarith [norm_nonneg c,norm_nonneg (d+c*b)]
  obtain ⟨b,c,e⟩ := affine_of_second_zero lower_open lower_connected (-Complex.I)
    (by simp [lowerDomain]) hol dd
  have ext : EqOn f (fun z => b*z+c) (closure lowerDomain) :=
    Set.EqOn.closure (fun _ hz => e _ hz) f.continuous (by fun_prop)
  have h := ext (lower_boundary (x := 0) (by simp))
  have k := ext (lower_boundary (x := 1) (by simp))
  simp [h0] at h
  simp [h1,← h] at k
  simpa [← h,← k,show (fun z : ℂ => z) = id from rfl] using ext

open Surface Surface.FiniteType Quasiconformal.Tensor Surface.Beltrami Thurston Thurston.Sphere
open scoped Manifold ContDiff OnePoint
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

theorem bers_zero_iff {η : tensors M.X} (small : ‖η‖ < 1) :
    (∀ z ∈ lowerDomain, H.bers η z = 0) ↔ EqOn (H.motion η) id (closure lowerDomain) := by
  let μ := H.parameters.liftDisk η small
  let f := planeSolution μ
  have a : f 0 = 0 := by
    change south ((solution μ).val ((0:ℂ):Y)) = _
    rw [(normalized μ).1,south_coe]
  have b : f 1 = 1 := by
    change south ((solution μ).val ((1:ℂ):Y)) = _
    rw [(normalized μ).2.1,south_coe]
  constructor
  · exact normalized_schwarzian_zero f a b
      (fun z hz => (H.motion_lower η small).analyticAt (lower_open.mem_nhds hz))
      (fun z hz => H.motion_lower_deriv_ne η small hz)
  · intro h z hz
    have e : H.motion η =ᶠ[𝓝 z] id := (lower_open.eventually_mem hz).mono
      (fun _ m => h (subset_closure m))
    rw [bers,e.iteratedDeriv_eq 3,e.iteratedDeriv_eq 2,e.deriv_eq]
    simp [iteratedDeriv_id]

end HyperbolicMotionData
end Teichmuller.Gardiner
end
