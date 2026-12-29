/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.TrivialIntegration
public import Foundations.Quasiconformal.AhlforsBers.GlobalDependence

@[expose] public section
/-! # Gardiner's analytic extremality argument on the normalized punctured sphere

Ahlfors–Bers dependence supplies both formerly conditional ray hypotheses.
The tent deformation integrates the annihilator in the essential-supremum
norm. The uniform relative coefficient estimate and Hamilton–Krushkal
duality then force every nonzero marked minimum to be of Teichmüller form.
No attainment theorem, Teichmüller existence, or invariance of domain
is used in this argument. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology Metric
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Beltrami Surface.SphereQuadratic
open Quasiconformal.AhlforsBers (normalizedSolution_joint_continuous rayFirstVariation_all)

/-- Ahlfors–Bers joint continuity applies along the entire segment of
any ray for which the coefficient norm is strictly less than one. -/
theorem ray_joint_of_small (η : Coeff) {t : ℝ} (ht : |t| * ‖η‖ < 1) :
    Continuous (fun z : I × Y => rayMap η ((z.1:ℝ)*t) z.2) := by
  let j : I × Y → Coeff × Y :=
    fun z => ((((z.1:ℝ)*t : ℝ):ℂ) • η,z.2)
  have cj : Continuous j := by
    exact ((Complex.continuous_ofReal.comp
      ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)).smul
        continuous_const).prodMk continuous_snd
  have small (s : I) : |(s:ℝ)*t| * ‖η‖ < 1 := by
    rw [abs_mul,abs_of_nonneg s.property.1,mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg η))
      s.property.2).trans_lt ht
  have eq (z : I × Y) : rayMap η ((z.1:ℝ)*t) z.2 = (solutionMap (j z).1).val (j z).2 := by
    unfold rayMap solution
    rw [rayCoeff_val (small z.1)]
  simp_rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro z
  have h : ‖(j z).1‖ < 1 := by
    change ‖((((z.1:ℝ)*t : ℝ):ℂ) • η)‖ < 1
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs] using small z.1
  have c := normalizedSolution_joint_continuous (j z).1 h (j z).2
  have ej : ((j z).1,(j z).2) = j z := Prod.eta _
  rw [ej] at c
  exact c.comp (f := j) cj.continuousAt

theorem rayJointContinuous_all (η : Coeff) : RayJointContinuous η := by
  have c : Continuous (fun t : ℝ => |t| * ‖η‖) := continuous_abs.mul continuous_const
  have ev : ∀ᶠ t : ℝ in 𝓝 0, |t| * ‖η‖ < 1 :=
    c.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨r,rp,hr⟩ := Metric.eventually_nhds_iff_ball.mp ev
  refine ⟨r/2,half_pos rp,fun t tn tl => ray_joint_of_small η (hr t ?_)⟩
  rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg tn]
  exact tl.trans_lt (half_lt_self rp)

/-- Every infinitesimally trivial direction for a finite normalized
marked sphere integrates to first order through marked-trivial maps. -/
theorem sphere_trivialDirections {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp) :
    SphereTrivialDirections P :=
  sphere_trivialDirections_of_ray hp hi h0 h1 rayFirstVariation_all rayJointContinuous_all

/-- Minimality among all normalized solutions in the prescribed
relative isotopy class. No metric or attainment assumption is implicit. -/
def SphereMarkedMinimum (P : Set Y) (μ : Disk) : Prop :=
  ∀ ω : Disk, SurfaceIsotopicRel (solution ω).val.toContinuousMap
      (solution μ).val.toContinuousMap P → ‖μ.val‖ ≤ ‖ω.val‖

/-- Gardiner's variational conclusion, with no remaining integration
hypothesis on the normalized marked sphere. -/
theorem sphere_infinitesimal_minimum_of_marked {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (μ : Disk) (minimum : SphereMarkedMinimum P μ) :
    ∀ ν : Coeff, (∀ q : Q P, sphereTest ν q = sphereTest μ.val q) →
      ‖μ.val‖ ≤ ‖ν‖ :=
  sphere_infinitesimal_minimum hp μ minimum (sphere_trivialDirections hp hi h0 h1)

/-- Hamilton–Krushkal norm equality for a genuine marked minimum. -/
theorem sphere_hamilton_of_marked_minimum {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (μ : Disk) (minimum : SphereMarkedMinimum P μ) :
    letI := sphereNormedGroup hp
    letI := sphereNormedSpace hp
    letI := NormedSpace.restrictScalars ℝ ℂ (Q P)
    ‖(spherePairing hp).eval μ.val‖ = ‖μ.val‖ := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  let := NormedSpace.restrictScalars ℝ ℂ (Q P)
  let : FiniteDimensional ℂ (Q P) := sphereFiniteDimensionalComplex
  let : FiniteDimensional ℝ (Q P) := Module.Finite.trans ℂ (Q P)
  apply (spherePairing hp).hamilton
  intro ν e
  apply sphere_infinitesimal_minimum_of_marked hp hi h0 h1 μ minimum ν
  intro q
  exact congrArg (fun l : Q P →L[ℝ] ℝ => l q) e

/-- Every nonzero minimum is represented by a single integrable
quadratic differential on the normalized punctured sphere. -/
theorem sphere_teichmuller_form_of_marked_minimum {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (μ : Disk) (positive : 0 < ‖μ.val‖) (minimum : SphereMarkedMinimum P μ) :
    ∃ q : Q P, dhNorm q = 1 ∧
      ∀ᵐ z : ℂ, μ.val z = (‖μ.val‖:ℂ) * phase (coeff q z) :=
  sphere_phase_of_marked_minimum hp μ positive minimum
    (sphere_trivialDirections hp hi h0 h1)

/-- Include the zero (conformal) case, with no assumption that the
cotangent space is nontrivial. -/
theorem sphere_marked_minimum_dichotomy {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (μ : Disk) (minimum : SphereMarkedMinimum P μ) :
    μ.val = 0 ∨ ∃ q : Q P, dhNorm q = 1 ∧
      ∀ᵐ z : ℂ, μ.val z = (‖μ.val‖:ℂ) * phase (coeff q z) := by
  by_cases hz : μ.val = 0
  · exact Or.inl hz
  · exact Or.inr (sphere_teichmuller_form_of_marked_minimum hp hi h0 h1 μ
      (norm_pos_iff.mpr hz) minimum)

/-- Normalize the norming differential to area one rather than the
Douady–Hubbard cotangent norm one. The phase is unchanged. -/
theorem sphere_unit_area_of_marked_minimum {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (μ : Disk) (positive : 0 < ‖μ.val‖) (minimum : SphereMarkedMinimum P μ) :
    ∃ q : Q P, area q = 1 ∧
      ∀ᵐ z : ℂ, μ.val z = (‖μ.val‖:ℂ) * phase (coeff q z) := by
  obtain ⟨q,hq,hphase⟩ := sphere_teichmuller_form_of_marked_minimum hp hi h0 h1 μ positive minimum
  refine ⟨(2:ℂ) • q,?_,?_⟩
  · have h : ‖(2:ℂ)‖ = 2 := by norm_num
    simpa only [dhNorm,area,coeff_smul,norm_mul,h,integral_const_mul] using hq
  · filter_upwards [hphase] with z hz
    rw [hz,coeff_smul]
    congr 1
    have hn : ‖(2:ℂ)‖ = 2 := by norm_num
    simp only [phase,map_mul,norm_mul,hn,Complex.ofReal_mul,Complex.ofReal_ofNat,map_ofNat]
    ring

end Teichmuller.Gardiner
end
