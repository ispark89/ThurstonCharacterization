/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.RingTopology
public import Foundations.RiemannSurfaces.Cylinders.AnnulusLift
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
open RiemannSurface.Cylinders Surface Surface.FiniteType
/-! # Oscillation from the ring inequality

The lower bound for the modulus of the image annulus gives quantitative
control of the oscillation. An area integral on a fundamental rectangle is
estimated using the lengths of the horizontal circles. The smooth change
of variables is only applied to a conformal parametrization of the annulus.
-/
open Set MeasureTheory Complex Metric
open scoped Manifold ENNReal
noncomputable section
namespace Quasiconformal.Rings
namespace RingEnergy

private theorem normalize (A : Cylinder (∅ : Set ℂ)) :
    ∃ B : Cylinder (∅ : Set ℂ), B.c = 1 ∧ B.h = A.modulus ∧ B.region = A.region := by
  obtain ⟨u,du,im,emb⟩ := unit_param A
  let B : Cylinder (∅ : Set ℂ) := {
    h := A.modulus
    c := 1
    hpos := div_pos A.hpos A.cpos
    cpos := zero_lt_one
    g := u
    hol := du
    avoids := fun _ _ => notMem_empty _
    embedded := fun z hz w hw => by simpa using emb z hz w hw }
  exact ⟨B,rfl,rfl,im⟩

private def rect (m : ℝ) : Set ℂ :=
  measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo (-(m/2)) (m/2))

private theorem rect_meas (m : ℝ) : MeasurableSet (rect m) :=
  (measurableSet_Ico.prod measurableSet_Ioo).preimage measurableEquivRealProd.measurable

private theorem rect_mem {m : ℝ} {z : ℂ} (hz : z ∈ rect m) : z ∈ strip m :=
  abs_lt.mpr hz.2

private theorem strip_open (m : ℝ) : IsOpen (strip m) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private theorem det_complex (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, normSq_apply]

variable (B : Cylinder (∅ : Set ℂ)) (hc : B.c = 1)
include hc

private theorem rect_inj : InjOn B.g (rect B.h) := by
  intro z hz w hw h
  obtain ⟨k,he⟩ := (B.embedded _ (rect_mem hz) _ (rect_mem hw)).mp h
  rw [hc,ofReal_one,mul_one] at he
  have eq : z.re = w.re + k := by rw [he, add_re, intCast_re]
  have hz1 : z.re ∈ Ico (0:ℝ) 1 := hz.1
  have hw1 : w.re ∈ Ico (0:ℝ) 1 := hw.1
  exact Complex.ext ((Int.fract_eq_self.mpr hz1).symm.trans
    (by rw [eq, Int.fract_add_intCast, Int.fract_eq_self.mpr hw1])) (by simp [he])

private theorem area_eq :
    volume (B.g '' rect B.h) = ∫⁻ z in rect B.h, ENNReal.ofReal (‖deriv B.g z‖ ^ 2) := by
  let D := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv B.g z)).restrictScalars ℝ
  have d := mdifferentiableOn_iff_differentiableOn.mp B.hol
  have df (z) (hz : z ∈ rect B.h) : HasFDerivWithinAt B.g (D z) (rect B.h) z := by
    have h := d.differentiableAt ((strip_open _).mem_nhds (rect_mem hz))
    exact (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (rect_meas B.h) df (rect_inj B hc)]
  simp only [D,det_complex,abs_sq]

private theorem horizontal {d y : ℝ} (hd : 0 ≤ d) (hy : |y| < B.h/2)
    (span : ∃ a b : ℝ, d ≤ 2 * dist (B.g (a + y * I)) (B.g (b + y * I))) :
    ENNReal.ofReal ((d/4)^2) ≤ ∫⁻ x in Ico (0:ℝ) 1,
      ENNReal.ofReal (‖deriv B.g (x + y * I)‖ ^ 2) := by
  let p : ℝ → ℂ := fun x => x + y * I
  let v : ℝ → ℂ := fun x => deriv B.g (p x)
  have hp (x : ℝ) : p x ∈ strip B.h := by
    simp [p, strip,hy]
  have diff := mdifferentiableOn_iff_differentiableOn.mp B.hol
  have da (x : ℝ) : HasDerivAt (B.g ∘ p) (v x) x := by
    have z := (diff.differentiableAt ((strip_open _).mem_nhds (hp x))).hasDerivAt
    have a : HasDerivAt (fun z : ℂ => z + y * I) 1 x := (hasDerivAt_id' _).add_const _
    have t := z.comp (x:ℂ) a
    rw [mul_one] at t
    exact t.comp_ofReal
  have cv : Continuous v := by
    have dc := (diff.deriv (strip_open _)).continuousOn
    exact dc.comp_continuous (by unfold p; fun_prop) hp
  have vi := cv.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have length (a : ℝ) :
      dist (B.g (p a)) (B.g (p 0)) ≤ ∫ x in (0:ℝ)..1, ‖v x‖ := by
    have e : B.g (p a) = B.g (p (Int.fract a)) := by
      apply (B.embedded _ (hp _) _ (hp _)).mpr
      refine ⟨⌊a⌋,?_⟩
      dsimp only [p]
      rw [hc, ofReal_one, mul_one, add_right_comm]
      have h := congrArg (fun x : ℝ => (x : ℂ)) (Int.fract_add_floor a)
      push_cast at h
      exact congrArg (fun x : ℂ => x + y * I) h.symm
    rw [e,dist_eq_norm]
    change ‖(B.g ∘ p) (Int.fract a) - (B.g ∘ p) 0‖ ≤ _
    have int := cv.intervalIntegrable (0:ℝ) (Int.fract a) (μ := volume)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => da x) int]
    exact (intervalIntegral.norm_integral_le_integral_norm (Int.fract_nonneg _)).trans
      (intervalIntegral.integral_mono_interval le_rfl (Int.fract_nonneg _)
        (Int.fract_lt_one a).le (Filter.Eventually.of_forall fun _ => norm_nonneg _) vi.norm)
  obtain ⟨a,b,hab⟩ := span
  have lower : d/4 ≤ ∫ x in (0:ℝ)..1, ‖v x‖ := by
    have tri := dist_triangle_right (B.g (p a)) (B.g (p b)) (B.g (p 0))
    change d ≤ 2 * dist (B.g (p a)) (B.g (p b)) at hab
    linarith [length a,length b]
  have sq : Continuous (fun x => ‖v x‖ ^ 2) := cv.norm.pow _
  have si := sq.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have le := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
    (vi.norm.const_mul (2*(d/4))) (si.add intervalIntegrable_const)
    (fun x _ => show 2*(d/4) * ‖v x‖ ≤ ‖v x‖ ^ 2 + (d/4)^2 by
      nlinarith [sq_nonneg (‖v x‖-d/4)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add si intervalIntegrable_const,
    intervalIntegral.integral_const] at le
  norm_num at le
  have low : (d/4)^2 ≤ ∫ x in (0:ℝ)..1, ‖v x‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left lower hd]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at low
  have si' : IntegrableOn (fun x => ‖v x‖ ^ 2) (Ico 0 1) :=
    (sq.integrableOn_Icc).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal si'
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal low

private theorem area_lower {d : ℝ} (hd : 0 ≤ d)
    (span : ∀ y : ℝ, |y| < B.h/2 → ∃ a b : ℝ,
      d ≤ 2 * dist (B.g (a + y * I)) (B.g (b + y * I))) :
    ENNReal.ofReal ((d/4)^2 * B.h) ≤ volume B.region := by
  let E : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖deriv B.g z‖ ^ 2)
  have me : Measurable E := ((measurable_deriv B.g).norm.pow_const _).ennreal_ofReal
  have vp := volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  have area := vp.setLIntegral_comp_preimage (rect_meas B.h) me
  refine le_trans ?_ (measure_mono (show B.g '' rect B.h ⊆ B.region from
    image_mono fun _ hz => rect_mem hz))
  rw [area_eq B hc]
  change _ ≤ ∫⁻ z in rect B.h, E z
  rw [← area]
  change _ ≤ ∫⁻ z in Ico (0:ℝ) 1 ×ˢ Ioo (-(B.h/2)) (B.h/2),
    E (measurableEquivRealProd.symm z) ∂(volume.prod volume)
  rw [setLIntegral_prod_symm (fun z => E (measurableEquivRealProd.symm z))
    (me.comp vp.measurable).aemeasurable]
  calc
    _ = ∫⁻ _y in Ioo (-(B.h/2)) (B.h/2), ENNReal.ofReal ((d/4)^2) := by
      rw [setLIntegral_const,Real.volume_Ioo,show B.h/2 - -(B.h/2) = B.h by ring,
        ENNReal.ofReal_mul (sq_nonneg _)]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      have e (x : ℝ) : measurableEquivRealProd.symm (x,y) = x + y * I := by
        apply Complex.ext <;> simp
      simp_rw [e]
      exact horizontal B hc hd (abs_lt.mpr hy) (span y (abs_lt.mpr hy))

end RingEnergy

/-- A common area bound for oscillation on all sufficiently interior balls.
Only the lower modulus estimate in the ring definition enters this proof. -/
theorem linear_oscillation {K : ℝ} (k1 : 1 ≤ K) :
    let C := 16 / (Real.log 2 / (2*Real.pi) / K)
    0 < C ∧ ∀ {D : Set ℂ} {f : ℂ → ℂ}, RingOn K D f → IsOpen D →
      ContinuousOn f D → InjOn f D → ∀ (x y : ℂ) (r : ℝ), 0 < r →
        Metric.closedBall x (4*r) ⊆ D → dist y x ≤ r →
        dist (f y) (f x) ^ 2 ≤ C * volume.real (f '' Metric.ball x (4*r)) := by
  let m := Real.log 2 / (2*Real.pi)
  have hm : 0 < m := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hk : 0 < K := zero_lt_one.trans_le k1
  let b := m / K
  have hb : 0 < b := div_pos hm hk
  change 0 < 16/b ∧ _
  refine ⟨by positivity,?_⟩
  intro D f q op cf inj x y r hr sub hy
  obtain ⟨A,reg,ma⟩ := round_ring x hr
  have small : A.region ⊆ Metric.ball x (4*r) := by
    rw [reg]
    exact fun _ h => h.2
  obtain ⟨A',eq,lo,_⟩ := q.2 A ((small.trans Metric.ball_subset_closedBall).trans sub)
  obtain ⟨B,hc,bh,im⟩ := RingEnergy.normalize A'
  have span' := q.loop_span op cf inj hr sub hy B (by rw [im,eq,reg])
  have area := RingEnergy.area_lower B hc dist_nonneg span'
  have le : b ≤ B.h := by
    rw [bh]
    rw [ma] at lo
    exact lo
  have ms : B.region ⊆ f '' Metric.ball x (4*r) := by
    rw [im,eq]
    exact image_mono small
  have fin : volume (f '' Metric.ball x (4*r)) ≠ ⊤ :=
    (measure_lt_top_mono (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall x (4*r)).image_of_continuousOn (cf.mono sub)).measure_lt_top).ne
  have lb : (dist (f y) (f x) / 4)^2 * b ≤ volume.real (f '' Metric.ball x (4*r)) :=
    (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans
      ((ENNReal.ofReal_le_iff_le_toReal fin).mp (area.trans (measure_mono ms)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith

theorem uniform_oscillation {K : ℝ} (k1 : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set ℂ} {f : ℂ → ℂ}, RingOn K D f → IsOpen D →
      ContinuousOn f D → InjOn f D → ∀ (x y : ℂ) (r : ℝ), 0 < r →
        Metric.closedBall x (4*r) ⊆ D → dist y x ≤ r →
        dist (f y) (f x) ^ 2 ≤ C * volume.real (f '' Metric.ball x (4*r)) := by
  exact ⟨_,(linear_oscillation k1).1,(linear_oscillation k1).2⟩

theorem RingOn.oscillation {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ}
    (q : RingOn K D f) (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℂ) (r : ℝ), 0 < r → Metric.closedBall x (4*r) ⊆ D →
      dist y x ≤ r → dist (f y) (f x) ^ 2 ≤ C * volume.real (f '' Metric.ball x (4*r)) := by
  obtain ⟨C,hC,h⟩ := uniform_oscillation q.1
  exact ⟨C,hC,h q op cf inj⟩

/-- The length-area estimate retains the exact modulus of an annulus
with arbitrary positive radii. This yields a logarithmic modulus of
continuity when the image has uniformly bounded area. -/
theorem RingOn.log_oscillation {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ}
    (q : RingOn K D f) (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D)
    {x y : ℂ} {l R : ℝ} (hl : 0 < l) (lr : l < R)
    (sub : Metric.closedBall x R ⊆ D) (hy : dist y x ≤ l) :
    (dist (f y) (f x)/4)^2 * (Real.log (R/l)/(2*Real.pi)/K) ≤
      volume.real (f '' Metric.ball x R) := by
  obtain ⟨A,reg,ma⟩ := round_ring_between x hl lr
  have small : A.region ⊆ Metric.ball x R := by
    rw [reg]
    exact fun _ h => h.2
  obtain ⟨A',eq,lo,_⟩ := q.2 A ((small.trans Metric.ball_subset_closedBall).trans sub)
  obtain ⟨B,hc,bh,im⟩ := RingEnergy.normalize A'
  have span' := q.loop_span_between op cf inj hl sub hy B (by rw [im,eq,reg])
  have area := RingEnergy.area_lower B hc dist_nonneg span'
  have le : Real.log (R/l)/(2*Real.pi)/K ≤ B.h := by
    rw [bh]
    rw [ma] at lo
    exact lo
  have ms : B.region ⊆ f '' Metric.ball x R := by
    rw [im,eq]
    exact image_mono small
  have fin : volume (f '' Metric.ball x R) ≠ ⊤ :=
    (measure_lt_top_mono (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall x R).image_of_continuousOn (cf.mono sub)).measure_lt_top).ne
  exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans
    ((ENNReal.ofReal_le_iff_le_toReal fin).mp (area.trans (measure_mono ms)))

/-- A common unit-disk target gives a uniform local modulus of
continuity for all K-ring embeddings. No derivative convergence or
normalization is needed because the target area is bounded. -/
theorem bounded_ring_modulus {D : Set ℂ} {K : ℝ} (one : 1 ≤ K)
    (op : IsOpen D) {x : ℂ} (hx : x ∈ D) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball x δ ⊆ D ∧
      ∀ f : ℂ → ℂ, RingOn K D f → ContinuousOn f D → InjOn f D →
        MapsTo f D (Metric.ball 0 1) →
        ∀ y ∈ Metric.ball x δ, dist (f y) (f x) < ε := by
  obtain ⟨R,Rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let A := volume.real (Metric.ball (0:ℂ) 1)
  let L := A / (ε/4)^2 + 1
  have an : 0 ≤ A := ENNReal.toReal_nonneg
  have sq : 0 < (ε/4)^2 := by positivity
  have lp : 0 < L := by dsimp [L]; positivity
  have kp : 0 < K := zero_lt_one.trans_le one
  let t := 2*Real.pi*K*L
  have tp : 0 < t := by dsimp [t]; positivity
  let δ := R / Real.exp t
  have dp : 0 < δ := div_pos Rp (Real.exp_pos _)
  have dr : δ < R := by
    apply (div_lt_iff₀ (Real.exp_pos t)).mpr
    have h : 1 < Real.exp t := Real.one_lt_exp_iff.mpr tp
    nlinarith [mul_pos Rp (sub_pos.mpr h)]
  have ratio : Real.log (R/δ)/(2*Real.pi)/K = L := by
    have e : R/δ = Real.exp t := by dsimp [δ]; field_simp
    rw [e,Real.log_exp]
    dsimp [t]
    field_simp
  refine ⟨δ,dp,(Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall dr.le)).trans sub,?_⟩
  intro f q c i maps y hy
  have h := q.log_oscillation op c i dp dr sub (Metric.mem_ball.mp hy).le
  rw [ratio] at h
  have hb : f '' Metric.ball x R ⊆ Metric.ball 0 1 :=
    (maps.mono_left (Metric.ball_subset_closedBall.trans sub)).image_subset
  have v := measureReal_mono hb (measure_ball_lt_top (μ := volume)).ne
  by_contra! le
  have low : (ε/4)^2 ≤ (dist (f y) (f x)/4)^2 := by
    apply pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e : (ε/4)^2 * L = A + (ε/4)^2 := by dsimp [L]; field_simp
  have contra := (mul_le_mul_of_nonneg_right low lp.le).trans (h.trans v)
  rw [e] at contra
  linarith


end Quasiconformal.Rings
end
