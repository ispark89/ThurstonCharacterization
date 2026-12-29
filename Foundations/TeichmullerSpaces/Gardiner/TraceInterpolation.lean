/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.InitialRepresentative
public import Foundations.TeichmullerSpaces.Hubbard.Distortion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
/-! # Interpolating a regular circle trace with a holomorphic approximation

A uniform bound on the tangential error suffices. Integration over the
shorter arc controls differences between two points of the trace.
The Wirtinger coefficients preserve the orientation throughout the
linear interpolation, including in the direction normal to the circle. -/
open Set Filter Topology Metric Surface.Beltrami
open scoped Real ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
namespace Trace

private theorem angle_bound {x y : ℂ} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) :
    ∃ θ : ℝ, circleMap 0 1 θ * y = x ∧ ‖θ‖ ≤ (π/2) * dist x y := by
  let θ := Complex.arg (x/y)
  have xy : ‖x/y‖ = 1 := by rw [norm_div,nx,ny,div_one]
  have rep : circleMap 0 1 θ * y = x := by
    have v := Complex.norm_mul_exp_arg_mul_I (x/y)
    rw [xy,Complex.ofReal_one,one_mul] at v
    have yn : y ≠ 0 := norm_pos_iff.mp (ny.symm ▸ zero_lt_one)
    rw [circleMap_zero,Complex.ofReal_one,one_mul,v,div_mul_cancel₀ _ yn]
  refine ⟨θ,rep,?_⟩
  have chord : dist x y = 2 * |Real.sin (θ/2)| := by
    calc
      dist x y = ‖(circleMap 0 1 θ - 1) * y‖ := by rw [dist_eq_norm,sub_mul,rep,one_mul]
      _ = ‖Complex.exp (Complex.I * (θ:ℂ)) - 1‖ := by
        rw [norm_mul,ny,mul_one,circleMap_zero,Complex.ofReal_one,one_mul,mul_comm (θ:ℂ)]
      _ = _ := by rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have half : |θ/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) zero_le_two
  have b := Real.mul_abs_le_abs_sin half
  rw [abs_div,abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at b
  rw [Real.norm_eq_abs,chord]
  have bp := Real.pi_pos
  field_simp at b
  linarith

/-- Integrate the tangential derivative of the error on the shorter arc. -/
private theorem trace_bound {q : ℂ → ℂ} {ε : ℝ} (ep : 0 < ε)
    (dq : ∀ w ∈ sphere (0:ℂ) 1, DifferentiableAt ℝ q w)
    (bd : ∀ w ∈ sphere (0:ℂ) 1, ‖fderiv ℝ q w (Complex.I * w)‖ ≤ ε)
    {x y : ℂ} (hx : x ∈ sphere (0:ℂ) 1) (hy : y ∈ sphere (0:ℂ) 1) :
    ‖q x - q y‖ ≤ ε * (π/2) * dist x y := by
  have ny := mem_sphere_zero_iff_norm.mp hy
  obtain ⟨θ,rep,ang⟩ := angle_bound (mem_sphere_zero_iff_norm.mp hx) ny
  let a (s : ℝ) := circleMap 0 1 s * y
  have ay : a 0 = y := by simp [a,circleMap_zero]
  have sph (s : ℝ) : a s ∈ sphere (0:ℂ) 1 := by
    unfold a
    rw [mem_sphere_zero_iff_norm,norm_mul,norm_circleMap_zero,ny,abs_one,mul_one]
  let v (s : ℝ) := fderiv ℝ q (a s) (Complex.I * a s)
  have d (s : ℝ) : HasDerivAt (q ∘ a) (v s) s := by
    have da : HasDerivAt a (Complex.I * a s) s := by
      have h := (hasDerivAt_circleMap 0 1 s).mul_const y
      rw [mul_comm _ Complex.I,mul_assoc] at h
      exact h
    exact (dq (a s) (sph s)).hasFDerivAt.comp_hasDerivAt s da
  have est := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (d s).hasDerivWithinAt) (fun s _ => bd (a s) (sph s)) (mem_univ 0) (mem_univ θ)
  rw [Function.comp_apply,Function.comp_apply,ay,show a θ = x from rep,sub_zero] at est
  rw [mul_assoc]
  exact est.trans (mul_le_mul_of_nonneg_left ang ep.le)

private theorem inverse_lipschitz (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : sphere (0:ℂ) 1 ⊆ e.source)
    (pos : ∀ w ∈ sphere (0:ℂ) 1, ChartPositive e w) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ sphere (0:ℂ) 1, ∀ y ∈ sphere (0:ℂ) 1,
      dist x y ≤ L * dist (e x) (e y) := by
  have cp := (isCompact_sphere (0:ℂ) 1).image_of_continuousOn (e.continuousOn.mono sub)
  have loc : LocallyLipschitzOn (e '' sphere (0:ℂ) 1) e.symm := by
    rintro _ ⟨w,hw,rfl⟩
    have inv : ChartPositive e.symm (e w) := (pos w hw).localInverse
      ((e.open_source.eventually_mem (sub hw)).mono (fun _ hv => e.left_inv hv))
    obtain ⟨L,V,nh,lip⟩ := inv.1.exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds nh,lip⟩
  obtain ⟨L,lip⟩ := loc.exists_lipschitzOnWith_of_compact cp
  refine ⟨(L:ℝ)+1,by positivity,fun x hx y hy => ?_⟩
  have b := lip.dist_le_mul _ (mem_image_of_mem e hx) _ (mem_image_of_mem e hy)
  rw [e.left_inv (sub hx),e.left_inv (sub hy)] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

private theorem uniform_gap (e : ℂ → ℂ)
    (pos : ∀ w ∈ sphere (0:ℂ) 1, ChartPositive e w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ sphere (0:ℂ) 1,
      δ ≤ ‖dz (fderiv ℝ e w)‖ - ‖dbar (fderiv ℝ e w)‖ := by
  let f (w : ℂ) := ‖dz (fderiv ℝ e w)‖ - ‖dbar (fderiv ℝ e w)‖
  have cf : ContinuousOn f (sphere (0:ℂ) 1) := by
    have c : Continuous (fun L : ℂ →L[ℝ] ℂ => ‖dz L‖ - ‖dbar L‖) := by
      unfold dz dbar
      fun_prop
    exact fun w hw => (c.continuousAt.comp
      ((pos w hw).1.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have nonempty : (sphere (0:ℂ) 1).Nonempty := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  obtain ⟨x,hx,m⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn nonempty cf
  exact ⟨f x,sub_pos.mpr (pos x hx).2,fun _ hw => m hw⟩

/-- On a unit tangent vector a complex-linear map can differ from the
linear part of the old differential by at most its antilinear norm
plus the trace error. -/
private theorem coefficient_bound (A B : ℂ →L[ℝ] ℂ) (hb : dbar B = 0)
    {u : ℂ} (nu : ‖u‖ = 1) {ε : ℝ} (err : ‖B u - A u‖ < ε) :
    ‖dz B - dz A‖ < ε + ‖dbar A‖ := by
  have eq : (dz B - dz A) * u = B u - A u + dbar A * conj u := by
    rw [Teichmuller.Hubbard.parts A,Teichmuller.Hubbard.parts B,hb]
    ring
  calc
    ‖dz B - dz A‖ = ‖(dz B - dz A) * u‖ := by rw [norm_mul,nu,mul_one]
    _ = ‖B u - A u + dbar A * conj u‖ := by rw [eq]
    _ ≤ ‖B u - A u‖ + ‖dbar A * conj u‖ := norm_add_le _ _
    _ < ε + ‖dbar A‖ := by
      rw [norm_mul,Complex.norm_conj,nu,mul_one]
      exact add_lt_add_left err _

private theorem interpolation_linear (A B : ℂ →L[ℝ] ℂ) (hb : dbar B = 0)
    {u : ℂ} (nu : ‖u‖ = 1) {ε : ℝ} (ep : 0 < ε)
    (gap : ε < ‖dz A‖ - ‖dbar A‖) (err : ‖B u - A u‖ < ε) (t : unitInterval) :
    ‖dbar (A + t.val • (B - A))‖ < ‖dz (A + t.val • (B - A))‖ := by
  have a : dz (A + t.val • (B - A)) = dz A + t.val • (dz B - dz A) := by
    change (A 1 + t.val • (B 1 - A 1) - Complex.I *
      (A Complex.I + t.val • (B Complex.I - A Complex.I))) / 2 = _
    simp only [dz,Complex.real_smul]
    ring
  have b : dbar (A + t.val • (B - A)) = (1-t.val) • dbar A := by
    have b' : dbar (A + t.val • (B - A)) = dbar A + t.val • (dbar B - dbar A) := by
      change (A 1 + t.val • (B 1 - A 1) + Complex.I *
        (A Complex.I + t.val • (B Complex.I - A Complex.I))) / 2 = _
      simp only [dbar,Complex.real_smul]
      ring
    rw [b',hb,zero_sub,smul_neg,← sub_eq_add_neg,sub_smul,one_smul]
  have nb := coefficient_bound A B hb nu err
  have low := norm_sub_norm_le (dz A) (-(t.val • (dz B - dz A)))
  rw [norm_neg,sub_neg_eq_add,norm_smul,Real.norm_of_nonneg t.property.1] at low
  rw [a,b,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
  linarith [mul_le_mul_of_nonneg_left nb.le t.property.1,
    mul_le_of_le_one_left ep.le t.property.2]

private theorem interpolation_positive {e p : ℂ → ℂ} {w : ℂ}
    (nw : ‖w‖ = 1) (ce : ChartPositive e w) (ap : AnalyticAt ℂ p w)
    {ε : ℝ} (ep : 0 < ε)
    (gap : ε < ‖dz (fderiv ℝ e w)‖ - ‖dbar (fderiv ℝ e w)‖)
    (err : ‖fderiv ℝ p w (Complex.I * w) - fderiv ℝ e w (Complex.I * w)‖ < ε)
    (t : unitInterval) : ChartPositive (fun v => e v + t.val • (p v - e v)) w := by
  have cp : ContDiffAt ℝ 1 p w := (ap.contDiffAt (n := 1)).restrict_scalars ℝ
  have dp := cp.differentiableAt one_ne_zero
  have de := ce.1.differentiableAt one_ne_zero
  have hb : dbar (fderiv ℝ p w) = 0 := by
    have d := ap.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [d.fderiv]
    change (1 * deriv p w + Complex.I * (Complex.I * deriv p w)) / 2 = 0
    rw [← mul_assoc,Complex.I_mul_I]
    ring
  have nu : ‖Complex.I * w‖ = 1 := by rw [norm_mul,Complex.norm_I,nw,one_mul]
  refine ⟨ce.1.add ((cp.sub ce.1).const_smul t.val),?_⟩
  change ‖dbar (fderiv ℝ (e + t.val • (p-e)) w)‖ < ‖dz (fderiv ℝ (e + t.val • (p-e)) w)‖
  rw [fderiv_add de ((dp.sub de).const_smul t.val),fderiv_const_smul (dp.sub de),
    fderiv_sub dp de]
  exact interpolation_linear _ _ hb nu ep gap err t

end Trace
open Trace

/-- Every sufficiently accurate holomorphic approximation of a regular
embedded circle can be joined to the original map by straight-line
interpolation through embedded traces with positive real Jacobian.
Only the derivative in the tangent direction enters the estimates. -/
theorem trace_interpolation (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : sphere (0:ℂ) 1 ⊆ e.source)
    (pos : ∀ w ∈ sphere (0:ℂ) 1, ChartPositive e w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℂ → ℂ,
      (∀ w ∈ sphere (0:ℂ) 1, AnalyticAt ℂ p w ∧ ‖p w - e w‖ < ε ∧
        ‖(fderiv ℝ p w) (Complex.I * w) - (fderiv ℝ (⇑e) w) (Complex.I * w)‖ < ε) →
      ∀ t : unitInterval,
        Set.InjOn (fun w => e w + t.val • (p w - e w)) (sphere (0:ℂ) 1) ∧
        ∀ w ∈ sphere (0:ℂ) 1, ChartPositive (fun v => e v + t.val • (p v - e v)) w := by
  obtain ⟨L,lp,inv⟩ := inverse_lipschitz e sub pos
  obtain ⟨δ,dp,gap⟩ := uniform_gap e pos
  have cpos := mul_pos lp (half_pos Real.pi_pos)
  obtain ⟨ε,ep,bd⟩ := exists_between (lt_min dp (one_div_pos.mpr cpos))
  have small : L * (ε * (π/2)) < 1 := by
    rw [mul_left_comm]
    exact (lt_div_iff₀ cpos).mp (lt_min_iff.mp bd).2
  refine ⟨ε,ep,fun p approx t => ⟨?_,?_⟩⟩
  · let q (w : ℂ) := p w - e w
    have dq (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) : DifferentiableAt ℝ q w :=
      ((approx w hw).1.differentiableAt.restrictScalars ℝ).sub
        ((pos w hw).1.differentiableAt one_ne_zero)
    have err (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) :
        ‖fderiv ℝ q w (Complex.I * w)‖ ≤ ε := by
      change ‖fderiv ℝ (p - ⇑e) w (Complex.I * w)‖ ≤ ε
      rw [fderiv_sub ((approx w hw).1.differentiableAt.restrictScalars ℝ)
        ((pos w hw).1.differentiableAt one_ne_zero)]
      exact (approx w hw).2.2.le
    intro x hx y hy he
    change e x + t.val • q x = e y + t.val • q y at he
    have diff : e x - e y = t.val • (q y - q x) := by
      rw [smul_sub,sub_eq_sub_iff_add_eq_add,he,add_comm (e y)]
    have est : dist (e x) (e y) ≤ ε * (π/2) * dist x y := by
      rw [dist_eq_norm,diff,norm_smul,Real.norm_of_nonneg t.property.1,norm_sub_rev (q y)]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (trace_bound ep dq err hx hy)
    by_contra ne
    have b := (inv x hx y hy).trans (mul_le_mul_of_nonneg_left est lp.le)
    rw [← mul_assoc] at b
    exact (mul_lt_of_lt_one_left (dist_pos.mpr ne) small).not_ge b
  · intro w hw
    exact interpolation_positive (mem_sphere_zero_iff_norm.mp hw) (pos w hw) (approx w hw).1
      ep ((lt_min_iff.mp bd).1.trans_le (gap w hw)) (approx w hw).2.2 t

end Teichmuller.Gardiner
end
