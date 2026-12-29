/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Holonomy

@[expose] public section
/-! # The relative position of two lifts in the disk

The coefficient R of the normal coordinate under an SU(1,1) change
of frame detects crossing and separation of real axes. The quantity
Y(z) is the signed hyperbolic sine of twice the distance to the real
diameter. A point in both open bands gives a strict upper bound on |R|. -/

open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Collar.Holonomy
open Complex U Polar
namespace Bands

/-- Signed displacement from the real diameter in the hyperboloid model.
The coordinates correspond to distances in curvature −4. -/
def Y (z : ℂ) : ℝ := 2*z.im/(1-normSq z)
def Xc (z : ℂ) : ℝ := 2*z.re/(1-normSq z)
def Tc (z : ℂ) : ℝ := (1+normSq z)/(1-normSq z)

def R (m : U) := m.a.re^2 - m.a.im^2 - m.b.re^2 + m.b.im^2
def P (m : U) := 2 * (m.a.re*m.b.im + m.a.im*m.b.re)
def Q (m : U) := 2 * (m.a.re*m.a.im + m.b.re*m.b.im)

theorem R_inv (m : U) : R m⁻¹ = R m := by
  change (conj m.a).re^2 - (conj m.a).im^2 - (-m.b).re^2 + (-m.b).im^2 = _
  simp [R]

theorem R_id {m : U} (v : m.valid) : R m ^ 2 + Q m ^ 2 = 1 + P m ^ 2 := by
  have E := congrArg (fun a : ℝ => a^2) (show normSq m.a - normSq m.b = 1 from v)
  simp only [normSq_apply] at E
  unfold R Q P
  linear_combination E

theorem Y_id {z : ℂ} (hz : z ∈ disk) :
    Tc z ^ 2 - Xc z ^ 2 = 1 + Y z ^ 2 := by
  have h := sub_pos.mpr (inside.mp hz)
  unfold Tc Xc Y
  field_simp
  rw [normSq_apply]
  ring

theorem Y_act {m : U} (v : m.valid) {z : ℂ} (hz : z ∈ disk) :
    Y (m.act z) = R m * Y z + P m * Tc z + Q m * Xc z := by
  have d := normSq_pos.mpr (den_ne v hz)
  have h := sub_pos.mpr (inside.mp hz)
  unfold Y Tc Xc
  rw [act, normSq_div, div_im, one_sub_div d.ne', norm_eq v z]
  field_simp
  simp only [den,R,P,Q,normSq_apply,add_re,add_im,conj_re,conj_im,mul_re,mul_im]
  ring

theorem Y_cay {z : ℂ} (hz : 0 < z.im) : Y (cay I z) = -z.re/z.im := by
  have h := normSq_pos.mpr (away_conj (a := I) (by simp) hz)
  unfold Y cay
  rw [normSq_div, div_im]
  rw [one_sub_div h.ne']
  have e : normSq (z - conj I) - normSq (z - I) = 4*z.im := by
    simp [normSq_apply]; ring
  rw [e]
  field_simp
  simp
  ring

theorem band_Y {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ band l) :
    |Y (cay I z)| < Real.sinh (2*eta l) := by
  have hi : 0 < z.im := hz.1
  rw [Y_cay hi,abs_div,abs_neg,abs_of_pos hi,div_lt_iff₀ hi]
  have le := (band_cos hl).mp hz
  have lt := pow_lt_pow_left₀ le (norm_nonneg z) (by decide : 2 ≠ 0)
  rw [Complex.sq_norm, normSq_apply,mul_pow,Real.cosh_sq] at lt
  have pos := (eta_formulas hl).1
  have h := Real.sinh_pos_iff.mpr (show 0 < 2 * eta l by positivity)
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos h hi).le
  rw [sq_abs,mul_pow]
  linarith

theorem invariant {m : U} (v : m.valid) {z : ℂ} (hz : z ∈ disk) :
    R m ^ 2 ≤ 1 + Y z ^ 2 + Y (m.act z) ^ 2 - 2 * R m * Y z * Y (m.act z) := by
  rw [Y_act v hz]
  have z0 := sq_nonneg (P m * Xc z + Q m * Tc z)
  linear_combination z0 + (Tc z ^ 2 - Xc z ^ 2)*(R_id v) +
    (1 - R m ^ 2)*(Y_id hz)


theorem overlap {m : U} (v : m.valid) {z : ℂ} (hz : z ∈ disk) {a b : ℝ}
    (ha : |Y (m.act z)| < Real.sinh a) (hb : |Y z| < Real.sinh b) :
    |R m| < Real.cosh (a+b) := by
  have h := invariant v hz
  have bc := (abs_nonneg _).trans_lt hb
  have ac := (abs_nonneg _).trans_lt ha
  have h' : -(R m * Y z * Y (m.act z)) ≤ |R m| * Real.sinh b * Real.sinh a := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)) ha.le
      (abs_nonneg _) (by positivity)
  have ha2 := pow_lt_pow_left₀ ha (abs_nonneg _) (by decide : 2 ≠ 0)
  have hb2 := pow_lt_pow_left₀ hb (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at ha2 hb2
  rw [Real.cosh_add,← sub_lt_iff_lt_add]
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le
  rw [mul_pow,Real.cosh_sq, Real.cosh_sq,sub_sq,sq_abs]
  linarith

theorem as_tanh {x : ℝ} (lo : -1 < x) (hi : x < 1) :
    ∃ t : ℝ, Real.tanh t = x := by
  let t := Real.log ((1+x)/(1-x)) / 2
  refine ⟨t, ?_⟩
  have h : Real.exp t * Real.exp t = (1+x)/(1-x) := by
    rw [← Real.exp_add,show t+t = Real.log ((1+x)/(1-x)) by unfold t; ring,
      Real.exp_log (div_pos (by linarith) (by linarith))]
  have e := (eq_div_iff (by linarith : 1-x ≠ 0)).mp h
  rw [Real.tanh_eq,div_eq_iff (by positivity),Real.exp_neg]
  field_simp
  linarith

theorem Y_zero {z : ℂ} (hz : z ∈ disk) (h : Y z = 0) :
    ∃ t : ℝ, z = ↑(Real.tanh t) := by
  have im : z.im = 0 := by
    have := (div_eq_zero_iff.mp h).resolve_right (sub_pos.mpr (inside.mp hz)).ne'
    linarith
  have lt := inside.mp hz
  rw [normSq_apply,im] at lt
  obtain ⟨t,he⟩ := as_tanh (show -1 < z.re by nlinarith) (by nlinarith)
  exact ⟨t,by rw [he]; exact Complex.ext rfl im⟩

theorem intersects {m : U} (v : m.valid) (h : R m ^ 2 < 1) :
    ∃ t s : ℝ, m.act ↑(Real.tanh t) = ↑(Real.tanh s) := by
  let f (x : ℝ) := P m * (1+x^2) + Q m * (2*x)
  have c : Continuous f := by unfold f; fun_prop
  have sign : f (-1)*f 1 < 0 := by
    unfold f
    nlinarith only [R_id v,h]
  have zero : (0:ℝ) ∈ f '' Icc (-1) 1 := by
    rcases mul_neg_iff.mp sign with ⟨u,w⟩|⟨u,w⟩
    · exact intermediate_value_Icc' (by norm_num) c.continuousOn ⟨w.le,u.le⟩
    · exact intermediate_value_Icc (by norm_num) c.continuousOn ⟨u.le,w.le⟩
  obtain ⟨x,⟨l,r⟩,e⟩ := zero
  have l' : -1 < x := l.lt_of_ne fun h => by rw [← h] at e; rw [e,zero_mul] at sign; exact lt_irrefl _ sign
  have r' : x < 1 := r.lt_of_ne fun h => by rw [h] at e; rw [e,mul_zero] at sign; exact lt_irrefl _ sign
  obtain ⟨t,et⟩ := as_tanh l' r'
  refine ⟨t, Y_zero (maps v (tanh_inside t)) ?_⟩
  rw [Y_act v (tanh_inside t), et,Y,Tc,Xc,ofReal_im,ofReal_re,normSq_ofReal,← pow_two]
  have d : 0 < 1-x^2 := by nlinarith
  field_simp
  unfold f at e
  linarith

def A (t : ℝ) : U := ⟨Real.cosh t,Real.sinh t⟩

theorem A_valid (t : ℝ) : (A t).valid := by
  simpa only [A,valid,normSq_ofReal,← pow_two] using Real.cosh_sq_sub_sinh_sq t

theorem A_line (t u : ℝ) :
    (A t).act ↑(Real.tanh u) = ↑(Real.tanh (t+u)) := by
  simpa [A,turn] using turn_line t u (k := 1) (w := 1) (map_one _) (map_one _)

def along (m : U) (t : ℝ) := (m * A t) * m⁻¹

theorem along_ar {m : U} (v : m.valid) (t : ℝ) : (along m t).a.re = Real.cosh t := by
  change ((m.a * (A t).a + m.b * conj (A t).b) * conj m.a +
    (m.a * (A t).b + m.b * conj (A t).a) * conj (-m.b)).re = _
  simp only [A,add_re,mul_re,mul_im,add_im,conj_re,conj_im,ofReal_re,ofReal_im,neg_re,neg_im]
  rw [valid,normSq_apply,normSq_apply] at v
  linear_combination Real.cosh t * v

theorem along_b (m : U) (t : ℝ) :
    (along m t).b = (m.a^2-m.b^2) * ↑(Real.sinh t) := by
  change (m.a * (A t).a + m.b * conj (A t).b) * (-m.b) +
    (m.a * (A t).b + m.b * conj (A t).a) * conj (conj m.a) = _
  simp only [A,conj_ofReal,starRingEnd_self_apply]
  ring

theorem along_br (m : U) (t : ℝ) : (along m t).b.re = R m * Real.sinh t := by
  rw [along_b]; simp only [R,pow_two,mul_re,sub_re,ofReal_re,ofReal_im]; ring

theorem R_along {m : U} (v : m.valid) (t : ℝ) :
    R (along m t) = 1 - 2 * (R m ^ 2-1) * Real.sinh t ^ 2 := by
  have d := mul_valid (mul_valid v (A_valid t)) (inv_valid v)
  change (along m t).valid at d
  rw [valid,normSq_apply,normSq_apply,along_ar v,along_br] at d
  conv => lhs; unfold R; rw [along_ar v,along_br]
  linear_combination -d + 2 * (Real.cosh_sq_sub_sinh_sq t)


theorem trace_along {m : U} (v : m.valid) (t u : ℝ) :
    (A t * along m u).tr = Real.cosh t * Real.cosh u + R m * Real.sinh t * Real.sinh u := by
  change ((A t).a * (along m u).a + (A t).b * conj (along m u).b).re = _
  simp only [A,mul_re,add_re,conj_re,ofReal_re,ofReal_im,along_ar v,along_br]
  ring

theorem A_deck {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p : ℂ → X} (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk)
    {t : ℝ} (per : Function.Periodic (fun s : ℝ => p ↑(Real.tanh s)) t) : Deck p (A t) := by
  have e : A t = turn t 1 1 := by simp [A,turn]
  rw [e]
  apply turn_deck hp t (map_one _) (map_one _)
  intro s
  rw [one_pow,one_mul,one_mul,one_mul,add_comm]
  exact per s

theorem A_inv (t : ℝ) : (A t)⁻¹ = A (-t) := by
  change U.mk (conj ↑(Real.cosh t)) (-↑(Real.sinh t)) = _
  rw [conj_ofReal, A,Real.cosh_neg,Real.sinh_neg,ofReal_neg]

theorem inv_act {m : U} (hm : m.valid) {z : ℂ} (hz : z ∈ disk) : m.act (m⁻¹.act z) = z := by
  rw [← act_mul hm (inv_valid hm) hz,mul_inv hm]
  simp [act,den]

theorem act_inv {m : U} (hm : m.valid) {z : ℂ} (hz : z ∈ disk) : m⁻¹.act (m.act z) = z := by
  have h : (m⁻¹)⁻¹ = m := by
    change U.mk (conj (conj m.a)) (- -m.b) = _
    simp
  simpa only [h] using inv_act (inv_valid hm) hz

variable {X : Type} {p q : ℂ → X} {m : U}

def Bridge (p q : ℂ → X) (m : U) : Prop :=
  m.valid ∧ ∀ z ∈ disk, p (m.act z) = q z

theorem reverse (e : Bridge p q m) : Bridge q p m⁻¹ :=
  ⟨inv_valid e.1,fun _ hz => (e.2 _ (maps (inv_valid e.1) hz)).symm.trans (congrArg p (inv_act e.1 hz))⟩

theorem transfer (e : Bridge p q m) {t : ℝ} (d : Deck q (A t)) : Deck p (along m t) := by
  refine ⟨mul_valid (mul_valid e.1 d.1) (inv_valid e.1),fun z hz => ?_⟩
  have hi := maps (inv_valid e.1) hz
  rw [along, act_mul (mul_valid e.1 d.1) (inv_valid e.1) hz,
    act_mul e.1 d.1 hi,e.2 _ (maps d.1 hi),d.2 _ hi,(reverse e).2 _ hz]

theorem along_ai (m : U) (t : ℝ) : (along m t).a.im = -P m⁻¹ * Real.sinh t := by
  change ((m.a * (A t).a + m.b * conj (A t).b) * conj m.a +
    (m.a * (A t).b + m.b * conj (A t).a) * conj (-m.b)).im =
      -(2 * ((conj m.a).re*(-m.b).im + (conj m.a).im*(-m.b).re)) * _
  simp only [A,add_re,mul_re,mul_im,add_im,conj_re,conj_im,ofReal_re,ofReal_im,neg_re,neg_im]
  ring

end Bands
end Surface.Collar.Holonomy
end
