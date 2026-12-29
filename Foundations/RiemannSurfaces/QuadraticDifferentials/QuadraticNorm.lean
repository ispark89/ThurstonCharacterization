/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticNodes

@[expose] public section
/-! # Norm and phase of integrable quadratic differentials on the sphere

These elementary facts were previously proved in QuadraticTrace.
They are independent of Teichmüller existence, pullback and dynamics.
-/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Surface.SphereQuadratic
variable {P : Set Y}

theorem coeff_regular_of_ne (hp : P.Finite) (q : Q P) (nz : q.val ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, AnalyticAt ℂ (coeff q) z ∧ coeff q z ≠ 0 := by
  classical
  filter_upwards [(nodes hp).finite_toSet.eventually_cofinite_notMem,
    q.val.roots.toFinset.finite_toSet.eventually_cofinite_notMem] with z hz hq
  have ne : (∏ a ∈ nodes hp, (z - a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun e => hz (e.symm ▸ ha)
  have ev : q.val.eval z ≠ 0 :=
    fun h => hq (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr h))
  rw [show coeff q = (fun w => q.val.eval w / ∏ a ∈ nodes hp, (w - a)) from
    funext (coeff_nodes hp q)]
  exact ⟨(q.val.differentiable.analyticAt z).fun_div
    ((nodes hp).analyticAt_fun_prod (fun a _ => analyticAt_id.sub analyticAt_const)) ne,
    div_ne_zero ev ne⟩

theorem coeff_regular (hp : P.Finite) (q : Q P) (hne : dhNorm q ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, AnalyticAt ℂ (coeff q) z ∧ coeff q z ≠ 0 := by
  exact coeff_regular_of_ne hp q fun h => hne (by simp [dhNorm, area, coeff, h])

def phase (w : ℂ) : ℂ := (starRingEnd ℂ) w / (‖w‖ : ℂ)

theorem phase_bound (w : ℂ) : ‖phase w‖ ≤ 1 := by
  by_cases h : w = 0
  · simp [h, phase]
  · simp [phase, Complex.norm_real, norm_ne_zero_iff.mpr h]

theorem phase_mul (w : ℂ) : phase w * w = (‖w‖ : ℂ) := by
  by_cases h : w = 0
  · simp [h, phase]
  rw [phase, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  field_simp

theorem phase_test (hp : P.Finite) (r : Q P) (hr : dhNorm r ≠ 0) :
    TestField (phase ∘ coeff r) := by
  refine ⟨⟨1, fun z => phase_bound _⟩, ?_⟩
  apply measurable_of_countable_not_continuousAt
  apply Set.Finite.countable
  apply eventually_cofinite.mp
  filter_upwards [coeff_regular hp r hr] with z h
  apply ContinuousAt.comp _ h.1.continuousAt
  have ne : (‖coeff r z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h.2
  unfold phase
  exact (by fun_prop : ContinuousAt (starRingEnd ℂ) (coeff r z)).div
    (by fun_prop) ne

theorem coeff_add (q r : Q P) (z : ℂ) : coeff (q+r) z = coeff q z + coeff r z := by
  simp [coeff, add_div]

theorem coeff_smul (c : ℂ) (q : Q P) (z : ℂ) : coeff (c • q) z = c * coeff q z := by
  simp [coeff, Polynomial.eval_smul, mul_div_assoc]

theorem dhNorm_nonneg (q : Q P) : 0 ≤ dhNorm q :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)

theorem dhCore (hp : P.Finite) :
    letI : Norm (Q P) := ⟨dhNorm⟩
    NormedSpace.Core ℂ (Q P) := by
  let : Norm (Q P) := ⟨dhNorm⟩
  constructor
  · constructor
    · exact dhNorm_nonneg
    · intro c q
      change dhNorm (c • q) = ‖c‖ * dhNorm q
      simp only [dhNorm, area, coeff_smul, norm_mul, integral_const_mul]
      ring
    · intro q r
      change dhNorm (q+r) ≤ dhNorm q + dhNorm r
      simp only [dhNorm, area, ← mul_add]
      rw [← integral_add (External.simple_poles_integrable hp q) (External.simple_poles_integrable hp r)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply integral_mono (External.simple_poles_integrable hp _)
        ((External.simple_poles_integrable hp q).add (External.simple_poles_integrable hp r))
      intro z
      simp only [Pi.add_apply, coeff_add]
      exact norm_add_le _ _
  intro q
  change dhNorm q = 0 ↔ q = 0
  constructor
  · intro eq
    apply Subtype.ext
    change q.val = 0
    by_contra ne
    have ae : ∀ᵐ z : ℂ, AnalyticAt ℂ (coeff q) z ∧ coeff q z ≠ 0 :=
      ae_iff.mpr ((eventually_cofinite.mp (coeff_regular_of_ne hp q ne)).measure_zero _)
    have zero := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
      (External.simple_poles_integrable hp q)).mp (by simpa [dhNorm, area] using eq)
    obtain ⟨z, ⟨_, nz⟩, hz⟩ := (ae.and zero).exists
    exact nz (norm_eq_zero.mp hz)
  · rintro rfl
    simp [dhNorm, area, coeff]

end Surface.SphereQuadratic
end
