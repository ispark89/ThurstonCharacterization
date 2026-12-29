/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticBase

@[expose] public section
/-! # Interpolation and integrability on the marked sphere

The polynomial and residue descriptions of meromorphic differentials with
simple poles agree. The affine partial fraction expansion shows that their
unsigned area is finite, independently of any Teichmüller metric. -/

open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold

namespace Surface
noncomputable section

namespace SphereQuadratic

variable {P P' : Set Y}

open Polynomial

/-- The finite interpolation nodes. The point at infinity contributes
only to the last of the three moment equations. -/
def nodes (hp : P.Finite) : Finset ℂ :=
  (show (finiteMarks P).Finite from hp.preimage OnePoint.coe_injective.injOn).toFinset

theorem mem_nodes (hp : P.Finite) (x : ℂ) : x ∈ nodes hp ↔ (x : Y) ∈ P :=
  Finite.mem_toFinset _

open scoped Classical in
theorem split_nodes (hp : P.Finite) :
    hp.toFinset = if (∞ : Y) ∈ P then insert ∞ ((nodes hp).image OnePoint.some)
      else (nodes hp).image OnePoint.some := by
  ext x
  induction x using OnePoint.rec with
  | coe z =>
    by_cases h : (∞ : Y) ∈ P <;> simp [h, mem_nodes]
  | infty =>
    by_cases h : (∞ : Y) ∈ P <;> simp [h]

open scoped Classical in
theorem nodes_card (hp : P.Finite) :
    P.ncard = if (∞ : Y) ∈ P then (nodes hp).card + 1 else (nodes hp).card := by
  rw [ncard_eq_toFinset_card _ hp, split_nodes]
  split <;> simp [Finset.card_image_of_injective _ OnePoint.coe_injective]

open scoped Classical in
def denom (s : Finset ℂ) (x : ℂ) : ℂ := ∏ y ∈ s.erase x, (x - y)

theorem denom_ne (s : Finset ℂ) (x : ℂ) : denom s x ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr (Finset.mem_erase.mp hi).1.symm

theorem principal_finite (hp : P.Finite) (q : Q P) {x : ℂ} (h : x ∈ nodes hp) :
    principal q x = q.val.eval x / denom (nodes hp) x := by
  classical
  have e : finiteMarks P \ {x} = ↑((nodes hp).erase x) := by
    ext z
    simp [mem_nodes, finiteMarks, and_comm]
  simp only [principal, (mem_nodes hp x).mp h, ite_true, e, finprod_mem_coe_finset, denom]

/-- The kth moment is the top possible coefficient of the polynomial
times X^k, as long as this product has degree below the number of nodes. -/
theorem moment (s : Finset ℂ) (u : ℂ → ℂ) (p : ℂ[X])
    (fit : ∀ x ∈ s, p.eval x / denom s x = u x) (k : ℕ)
    (deg : p.degree < ↑(s.card - k)) :
    (∑ x ∈ s, u x * x ^ k) = p.coeff (s.card - (k + 1)) := by
  classical
  by_cases hz : p = 0
  · rw [hz] at fit ⊢
    rw [coeff_zero]
    apply Finset.sum_eq_zero
    intro x hx
    simp [← fit x hx]
  rw [degree_eq_natDegree hz, Nat.cast_lt] at deg
  have lt : (p * X ^ k).degree < ↑s.card := by
    rw [degree_mul_X_pow, degree_eq_natDegree hz, ← Nat.cast_add, Nat.cast_lt]
    omega
  have sum := Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn lt
  rw [coeff_mul_X_pow', ite_eq_left (by omega), show s.card - 1 - k = s.card - (k + 1) by omega] at sum
  rw [sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← fit x hx]
  simp [denom, div_mul_eq_mul_div]

/-- Each successive vanishing moment lowers the degree bound by one. -/
theorem moment_zero (s : Finset ℂ) (u : ℂ → ℂ) (p : ℂ[X])
    (fit : ∀ x ∈ s, p.eval x / denom s x = u x) (k : ℕ)
    (deg : p.degree < ↑(s.card - k)) :
    (∑ x ∈ s, u x * x ^ k) = 0 ↔ p.degree < ↑(s.card - (k + 1)) := by
  rw [moment s u p fit k deg]
  refine ⟨fun h => ?_, coeff_eq_zero_of_degree_lt⟩
  rw [degree_lt_iff_coeff_zero] at deg ⊢
  intro m hm
  by_cases he : m = s.card - (k + 1)
  · rwa [he]
  exact deg m (by omega)

/-- Test the vector fields 1, z, and z². At infinity the latter has
coefficient −1 in the reciprocal coordinate. -/
theorem cotangent_iff (hp : P.Finite) (u : Y → ℂ)
    (off : ∀ x ∉ P, u x = 0) :
    u ∈ moduliCotangent P hp ↔
      (∑ x ∈ nodes hp, u x * x ^ 0) = 0 ∧
      (∑ x ∈ nodes hp, u x * x ^ 1) = 0 ∧
      (∑ x ∈ nodes hp, u x * x ^ 2) = u ∞ := by
  classical
  have formula (a b c : ℂ) :
      (∑ x ∈ hp.toFinset, u x * mobiusField a b c x) =
        a * ((∑ x ∈ nodes hp, u x * x ^ 2) - u ∞) +
        b * (∑ x ∈ nodes hp, u x * x ^ 1) + c * (∑ x ∈ nodes hp, u x * x ^ 0) := by
    have base : (∑ x ∈ hp.toFinset, u x * mobiusField a b c x) =
        u ∞ * (-a) + ∑ x ∈ nodes hp, u x * (a * x ^ 2 + b * x + c) := by
      rw [split_nodes hp]
      split
      · rw [Finset.sum_insert (by simp), Finset.sum_image OnePoint.coe_injective.injOn]
        rfl
      · rename_i h
        rw [Finset.sum_image OnePoint.coe_injective.injOn, off ∞ h, zero_mul, zero_add]
        rfl
    rw [base, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [pow_zero, pow_one, mul_one, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm a (u _), mul_left_comm b (u _), mul_comm c (u _)]
    ring
  constructor
  · rintro ⟨_, h⟩
    simp_rw [formula] at h
    exact ⟨by simpa using h 0 0 1, by simpa using h 0 1 0, sub_eq_zero.mp (by simpa using h 1 0 0)⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨off, fun a b c => by rw [formula, h₀, h₁, h₂]; ring⟩

/-- A finite interpolation polynomial represents a cotangent vector
precisely when its degree and its principal part at infinity are correct. -/
theorem interpolation_criterion (hp : P.Finite) (u : Y → ℂ) (p : ℂ[X])
    (off : ∀ x ∉ P, u x = 0)
    (fit : ∀ x ∈ nodes hp, p.eval x / denom (nodes hp) x = u x)
    (deg : p.degree < ↑(nodes hp).card) :
    u ∈ moduliCotangent P hp ↔
      p.degree < ↑(P.ncard - 3) ∧ (∞ ∈ P → p.coeff (P.ncard - 4) = u ∞) := by
  let v := fun z : ℂ => u z
  have zero := moment_zero (nodes hp) v p fit 0 deg
  have one := moment_zero (nodes hp) v p fit 1
  have two := moment_zero (nodes hp) v p fit 2
  have top := moment (nodes hp) v p fit 2
  have two_le : P.ncard - 3 ≤ (nodes hp).card - 2 := by
    rw [nodes_card hp]
    split <;> omega
  rw [cotangent_iff hp u off]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    have d₂ := (one (zero.mp h₀)).mp h₁
    by_cases h : (∞ : Y) ∈ P
    · rw [nodes_card hp, ite_eq_left h]
      rw [show (nodes hp).card + 1 - 3 = (nodes hp).card - 2 by omega,
          show (nodes hp).card + 1 - 4 = (nodes hp).card - 3 by omega]
      exact ⟨d₂, fun _ => (top d₂).symm.trans h₂⟩
    · refine ⟨?_, fun t => (h t).elim⟩
      rw [nodes_card hp, ite_eq_right h]
      exact (two d₂).mp (h₂.trans (off ∞ h))
  · rintro ⟨d, hi⟩
    have d₂ : p.degree < ↑((nodes hp).card - 2) :=
      d.trans_le (Nat.cast_le.mpr two_le)
    have d₁ : p.degree < ↑((nodes hp).card - 1) :=
      d₂.trans_le (Nat.cast_le.mpr (by omega))
    refine ⟨zero.mpr d₁, (one d₁).mpr d₂, ?_⟩
    by_cases h : (∞ : Y) ∈ P
    · have e := hi h
      rw [nodes_card hp, ite_eq_left h,
          show (nodes hp).card + 1 - 4 = (nodes hp).card - 3 by omega] at e
      exact (top d₂).trans e
    · rw [nodes_card hp, ite_eq_right h] at d
      exact ((two d₂).mpr d).trans (off ∞ h).symm

theorem nodes_degree (hp : P.Finite) (q : Q P) :
    q.val.degree < ↑(nodes hp).card := by
  apply (mem_degreeLT.mp q.property).trans_le
  apply Nat.cast_le.mpr
  rw [nodes_card hp]
  split <;> omega

theorem principal_mem (hp : P.Finite) (q : Q P) :
    principalMap P q ∈ moduliCotangent P hp := by
  have off : ∀ x ∉ P, principal q x = 0 := fun x hx => by simp [principal, hx]
  exact (interpolation_criterion hp (principal q) q.val off
    (fun _ hx => (principal_finite hp q hx).symm) (nodes_degree hp q)).mpr
      ⟨mem_degreeLT.mp q.property, fun h => by simp [principal, h]⟩

theorem principal_injective (hp : P.Finite) : Function.Injective (principalMap P) := by
  classical
  intro q r h
  apply Subtype.ext
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq (nodes hp)
    (nodes_degree hp q) (nodes_degree hp r) ?_
  intro x hx
  have eq : principal q x = principal r x := congrFun h x
  rw [principal_finite hp q hx, principal_finite hp r hx] at eq
  exact (div_left_inj₀ (denom_ne _ _)).mp eq

theorem principal_surjective (hp : P.Finite) (u : Y → ℂ) (hu : u ∈ moduliCotangent P hp) :
    ∃ q : Q P, principalMap P q = u := by
  classical
  let data := fun x : ℂ => u x * denom (nodes hp) x
  let p := Lagrange.interpolate (nodes hp) id data
  have fit : ∀ x ∈ nodes hp, p.eval x / denom (nodes hp) x = u x := by
    intro x hx
    have eq : p.eval x = data x :=
      Lagrange.eval_interpolate_at_node data Function.injective_id.injOn hx
    rw [eq, show data x = u x * denom (nodes hp) x from rfl, mul_div_cancel_right₀ _ (denom_ne _ _)]
  have lt : p.degree < ↑(nodes hp).card :=
    Lagrange.degree_interpolate_lt data Function.injective_id.injOn
  obtain ⟨bound, inf⟩ := (interpolation_criterion hp u p hu.1 fit lt).mp hu
  let q : Q P := ⟨p, mem_degreeLT.mpr bound⟩
  refine ⟨q, ?_⟩
  ext x
  change principal q x = u x
  by_cases h : x ∈ P
  · induction x using OnePoint.rec with
    | coe z =>
      have hz := (mem_nodes hp z).mpr h
      exact (principal_finite hp q hz).trans (fit z hz)
    | infty =>
      simp only [principal, h, ite_true]
      exact inf h
  · simp [principal, h, hu.1 _ h]

theorem poles_subset (q : Q P) : poles q ⊆ P := by
  intro x hx
  by_contra h
  exact hx (by simp [principal, h])

/-- Apply the cotangent description again on the actual support. There
are no nonzero differentials on a sphere with fewer than four marks. -/
theorem four_poles (hp : P.Finite) (q : Q P) (hne : dhNorm q ≠ 0) :
    4 ≤ (poles q).ncard := by
  by_contra small
  have fin := hp.subset (poles_subset q)
  have hu : principalMap P q ∈ moduliCotangent (poles q) fin := by
    refine ⟨fun x hx => not_ne_iff.mp hx, fun a b c => ?_⟩
    rw [← (principal_mem hp q).2 a b c]
    apply Finset.sum_subset (Finite.toFinset_mono (poles_subset q))
    intro x _ hx
    have : principalMap P q x = 0 := not_ne_iff.mp fun he => hx (fin.mem_toFinset.mpr he)
    rw [this, zero_mul]
  obtain ⟨r, hr⟩ := principal_surjective fin _ hu
  have e : r = 0 := by
    have hd := mem_degreeLT.mp r.property
    have hd0 : r.val.degree < ↑(0 : ℕ) := hd.trans_le (Nat.cast_le.mpr (by omega))
    apply Subtype.ext
    change r.val = 0
    by_contra hne'
    rw [degree_eq_natDegree hne', Nat.cast_lt] at hd0
    omega
  have eq : q = 0 := principal_injective hp (hr.symm.trans (by rw [e, map_zero, map_zero]))
  apply hne
  simp [eq, dhNorm, area, SphereQuadratic.coeff]

end SphereQuadratic

open SphereQuadratic

namespace SphereQuadratic
variable {P : Set Y}

theorem coeff_nodes (hp : P.Finite) (q : Q P) (z : ℂ) :
    coeff q z = q.val.eval z / ∏ a ∈ nodes hp, (z - a) := by
  have eq : finiteMarks P = ↑(nodes hp) := (Finite.coe_toFinset _).symm
  rw [coeff, eq, finprod_mem_coe_finset]

/-- Barycentric interpolation gives the partial fraction decomposition
of an integrable differential on the affine chart. -/
theorem partial_fractions (hp : P.Finite) (q : Q P) {z : ℂ} (hz : z ∉ nodes hp) :
    coeff q z = ∑ w ∈ nodes hp, principal q w / (z - w) := by
  classical
  have interp := Lagrange.eq_interpolate (v := id) Function.injective_id.injOn
    (nodes_degree hp q)
  have hne : ∀ w ∈ nodes hp, z ≠ id w := fun w hw eq => hz (eq.symm ▸ hw)
  have ne : (∏ w ∈ nodes hp, (z - w)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (hne _ ha)
  rw [coeff_nodes hp, interp, Lagrange.eval_interpolate_not_at_node _ hne,
      Lagrange.eval_nodal]
  simp only [id_eq, mul_div_cancel_left₀ _ ne]
  apply Finset.sum_congr rfl
  intro w hw
  rw [principal_finite hp q hw, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]
  simp only [id_eq, denom, div_eq_mul_inv]
  ring

open Metric

/-- A translated Cauchy kernel is absolutely integrable on every bounded disk. -/
theorem cauchy_local (w : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ => (z - w)⁻¹) (ball 0 R) := by
  have hz : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 (R + ‖w‖)) := by
    apply (integrableOn_fun_norm_addHaar volume (f := fun x : ℝ => x⁻¹)).mpr
    have hc : IntegrableOn (fun _ => (1 : ℝ)) (Ioo 0 (R + ‖w‖)) := integrableOn_const
    refine hc.congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp [Complex.finrank_real_complex, ht.1.ne']
  have h := ((integrable_indicator_iff measurableSet_ball).mpr hz).comp_sub_right w
  apply (integrable_norm_iff (by fun_prop : AEStronglyMeasurable
    (fun z : ℂ => (z - w)⁻¹) (volume.restrict (ball 0 R)))).mp
  refine h.integrableOn.congr_fun ?_ measurableSet_ball
  intro z hz'
  have sub : z - w ∈ ball 0 (R + ‖w‖) := by
    rw [mem_ball_zero_iff] at hz' ⊢
    exact (norm_sub_le _ _).trans_lt (by linarith)
  simp only [indicator_of_mem sub, norm_inv]

/-- In two real dimensions a cubic decay bound suffices at infinity. -/
theorem cubic_tail (R : ℝ) (hr : 1 < R) :
    IntegrableOn (fun z : ℂ => (‖z‖ ^ 3)⁻¹) (ball 0 R)ᶜ := by
  let g := (Ioi (1 : ℝ)).indicator (fun t => (t ^ 3)⁻¹)
  have h : Integrable (fun z : ℂ => g ‖z‖) := by
    apply (integrable_fun_norm_addHaar volume (f := g)).mpr
    have h₀ : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi 1) := by
      apply (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).congr_fun _ measurableSet_Ioi
      intro t ht
      simp only [Real.rpow_neg (show 0 ≤ t by linarith [show (1:ℝ) < t from ht]), Real.rpow_two]
    have h₁ := (integrable_indicator_iff measurableSet_Ioi).mpr h₀
    refine h₁.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro t ht
    by_cases h : t ∈ Ioi (1:ℝ)
    · simp only [g, indicator_of_mem h, Complex.finrank_real_complex, Nat.reduceSub, pow_one,
        smul_eq_mul]
      have hn : t ≠ 0 := (show 0 < t from ht).ne'
      field_simp
    · simp [g, h]
  refine h.integrableOn.congr_fun ?_ measurableSet_ball.compl
  intro z hz
  have u : R ≤ ‖z‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hz
  exact indicator_of_mem (show ‖z‖ ∈ Ioi 1 from hr.trans_le u) _


theorem cauchy_tail (w a : ℂ) (R : ℝ) (hr : 1 < R) (hw : 2*‖w‖ ≤ R) :
    IntegrableOn (fun z : ℂ => a / (z^2 * (z-w))) (ball 0 R)ᶜ := by
  apply ((cubic_tail R hr).const_mul (2*‖a‖)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have u : R ≤ ‖z‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hz
  have v : 0 < ‖z‖ := by linarith
  have wle : ‖z‖ ≤ 2 * ‖z-w‖ := by linarith [norm_sub_norm_le z w]
  have v' : 0 < ‖z-w‖ := by linarith
  simp only [norm_div, norm_mul, norm_pow, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ‖a‖ * ‖z‖^2 * ‖z‖ := by ring
    _ ≤ ‖a‖ * ‖z‖^2 * (2 * ‖z-w‖) := by gcongr
    _ = _ := by ring

/-- Subtract the first two moments in the partial fraction expansion. -/
theorem expanded_at_infty {P : Set Y} (hp : P.Finite) (q : Q P) {z : ℂ}
    (hz : z ∉ nodes hp) (nz : z ≠ 0) :
    coeff q z = ∑ w ∈ nodes hp, (principal q w * w^2) / (z^2 * (z-w)) := by
  obtain ⟨h₀,h₁,_⟩ := (cotangent_iff hp (principal q)
    (fun x hx => by simp [principal, hx])).mp (principal_mem hp q)
  simp only [pow_zero,mul_one,pow_one] at h₀ h₁
  rw [partial_fractions hp q hz]
  calc
    _ = ∑ w ∈ nodes hp, ((principal q w * w^2) / (z^2 * (z-w)) +
        principal q w / z + principal q w * w / z^2) := by
      refine Finset.sum_congr rfl ?_
      intro w hw
      have ne : z - w ≠ 0 := sub_ne_zero.mpr (fun e => hz (e.symm ▸ hw))
      field_simp
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div,h₀,h₁,zero_div,zero_div,add_zero,add_zero]

end SphereQuadratic

/-- Simple poles are locally area-integrable. The vanishing moments
give cubic decay at infinity in the affine chart. -/
theorem External.simple_poles_integrable {P : Set Y} (hp : P.Finite) (q : Q P) :
    Integrable (fun z => ‖coeff q z‖) := by
  classical
  obtain ⟨B,hB⟩ := ((nodes hp).image (fun w => 2*‖w‖)).exists_le
  let R := 2 + |B|
  have hr : 1 < R := by unfold R; linarith [abs_nonneg B]
  have hw (w) (h : w ∈ nodes hp) : 2*‖w‖ ≤ R := by
    have b : 2*‖w‖ ≤ B := hB _ (Finset.mem_image_of_mem _ h)
    unfold R
    linarith [le_abs_self B]
  have avoids : ∀ᵐ z : ℂ, z ∉ nodes hp := by
    rw [ae_iff]
    simpa using (nodes hp).finite_toSet.measure_zero volume
  have h₁ : IntegrableOn (coeff q) (Metric.ball 0 R) := by
    have h (w) (_ : w ∈ nodes hp) : IntegrableOn (fun z : ℂ => principal q w / (z-w))
        (Metric.ball 0 R) := by
      simpa only [div_eq_mul_inv,IntegrableOn] using (cauchy_local w R).const_mul (principal q w)
    refine (integrable_finsetSum (nodes hp) h).congr ?_
    filter_upwards [ae_restrict_of_ae avoids] with z hz using (partial_fractions hp q hz).symm
  have h₂ : IntegrableOn (coeff q) (Metric.ball 0 R)ᶜ := by
    have h (w : ℂ) (h : w ∈ nodes hp) := cauchy_tail w (principal q w * w^2) R hr (hw w h)
    refine (integrable_finsetSum (nodes hp) h).congr ?_
    filter_upwards [ae_restrict_of_ae avoids, ae_restrict_mem measurableSet_ball.compl] with z hz hn
    have nz : z ≠ 0 := by
      rintro rfl
      exact hn (Metric.mem_ball_self (by linarith))
    exact (expanded_at_infty hp q hz nz).symm
  have h := h₁.union h₂
  rw [union_compl_self, integrableOn_univ] at h
  exact h.norm


end
end Surface
