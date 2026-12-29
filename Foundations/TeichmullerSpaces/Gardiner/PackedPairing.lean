/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.Existence
public import Foundations.TeichmullerSpaces.Gardiner.IntegralEquality

@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType
open Quasiconformal.Tensor Surface.SphereQuadratic
open scoped Manifold ContDiff BigOperators ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X}

/-- A finite disjoint coordinate packing of the intrinsic area.
The pieces need not cover the surface for the integral inequality. -/
structure PreferredPacking (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  n : ℕ
  center : Fin n → X
  piece : Fin n → Set ℂ
  measurable : ∀ i, MeasurableSet (piece i)
  inside : ∀ i, piece i ⊆ (chartAt ℂ (center i)).target
  disjoint : ∀ i j, i ≠ j →
    Disjoint ((chartAt ℂ (center i)).symm '' piece i)
      ((chartAt ℂ (center j)).symm '' piece j)

namespace PreferredPacking
variable (A : PreferredPacking X)

def coord (i : Fin A.n) : Coordinate X :=
  ⟨chartAt ℂ (A.center i),chart_mem_atlas _ _⟩

def mass (q : QuadraticDifferential P) (i : Fin A.n) : ℝ :=
  ∫ z in A.piece i, ‖q.coeff (A.coord i) z‖

def totalMass (q : QuadraticDifferential P) : ℝ :=
  ∑ i, A.mass q i

/-- The sign matches TensorOf, which uses the negative stretch convention. -/
def test (μ : tensors X) (q : QuadraticDifferential P) (i : Fin A.n) : ℝ :=
  ∫ z in A.piece i, -(μ.val (localParam (A.center i)) z * q.coeff (A.coord i) z).re

def totalTest (μ : tensors X) (q : QuadraticDifferential P) : ℝ :=
  ∑ i, A.test μ q i

omit [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem mass_nonneg (q : QuadraticDifferential P) (i : Fin A.n) : 0 ≤ A.mass q i :=
  integral_nonneg (fun _ => norm_nonneg _)

omit [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem mass_integrable (q : QuadraticDifferential P) (i : Fin A.n) :
    Integrable (fun z => ‖q.coeff (A.coord i) z‖) (volume.restrict (A.piece i)) :=
  (q.integrable (A.coord i)).mono_set (A.inside i)

omit [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- Measurability including the marked points follows by zero extension
of the continuous coefficient on the open regular chart. -/
theorem coeff_measurable [T2Space X] (fin : P.Finite)
    (q : QuadraticDifferential P) (i : Fin A.n) :
    Measurable (q.coeff (A.coord i)) := by
  classical
  let e := A.coord i
  let T := e.val.target ∩ e.val.symm ⁻¹' Pᶜ
  have op : IsOpen T := e.val.continuousOn_symm.isOpen_inter_preimage
    e.val.open_target fin.isClosed.isOpen_compl
  have c : ContinuousOn (q.coeff e) T :=
    fun z hz => (q.analytic e z hz.1 hz.2).continuousAt.continuousWithinAt
  have eq : q.coeff e = T.piecewise (q.coeff e) (fun _ => 0) := by
    classical
    ext z
    by_cases hz : z ∈ T
    · rw [piecewise_eq_of_mem T _ _ hz]
    · rw [piecewise_eq_of_notMem T _ _ hz]
      exact q.zero_off e z (by simpa only [T,mem_inter_iff,mem_preimage,mem_compl_iff,not_and_or,not_not] using hz)
  rw [eq]
  exact c.measurable_piecewise continuousOn_const op.measurableSet

variable [T2Space X] (fin : P.Finite)
include fin

theorem test_integrable (μ : tensors X) (q : QuadraticDifferential P) (i : Fin A.n) :
    Integrable (fun z => -(μ.val (localParam (A.center i)) z * q.coeff (A.coord i) z).re)
      (volume.restrict (A.piece i)) := by
  have iq : Integrable (q.coeff (A.coord i)) (volume.restrict (A.piece i)) :=
    (integrable_norm_iff (A.coeff_measurable fin q i).aestronglyMeasurable).mp (A.mass_integrable q i)
  have m := (Lp.memLp (μ.val (localParam (A.center i)))).restrict (A.piece i)
  exact (iq.mul_of_top_right m).re.neg.congr (Eventually.of_forall fun z => by rfl)

theorem test_bound (μ : tensors X) (q : QuadraticDifferential P) (i : Fin A.n) :
    |A.test μ q i| ≤ ‖μ‖ * A.mass q i := by
  unfold test mass
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (A.test_integrable fin μ q i).abs ((A.mass_integrable q i).const_mul ‖μ‖)
  filter_upwards [ae_restrict_of_ae
    (Surface.Beltrami.ae_bound (μ.val (localParam (A.center i))))] with z hz
  rw [abs_neg]
  exact (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hz.trans (μ.val.norm_coe_le_norm _)) (norm_nonneg _))

theorem totalTest_bound (μ : tensors X) (q : QuadraticDifferential P) :
    |A.totalTest μ q| ≤ ‖μ‖ * A.totalMass q := by
  unfold totalTest totalMass
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => A.test_bound fin μ q i

/-- Equality in a finite sum of nonnegative deficits forces equality in
every piece, not merely in their average. -/
theorem piece_equality (μ : tensors X) (q : QuadraticDifferential P)
    (eq : A.totalTest μ q = ‖μ‖ * A.totalMass q) (i : Fin A.n) :
    A.test μ q i = ‖μ‖ * A.mass q i := by
  have le (j : Fin A.n) : A.test μ q j ≤ ‖μ‖ * A.mass q j :=
    (le_abs_self _).trans (A.test_bound fin μ q j)
  have sum : (∑ j, (‖μ‖ * A.mass q j - A.test μ q j)) = 0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    exact sub_eq_zero.mpr eq.symm
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (le j))).mp sum i
    (Finset.mem_univ i)
  exact (sub_eq_zero.mp h).symm

/-- The norming equality recovers the signed quadratic direction
almost everywhere on every coordinate piece. -/
theorem phase_of_total_equality (μ : tensors X) (q : QuadraticDifferential P)
    (eq : A.totalTest μ q = ‖μ‖ * A.totalMass q) (i : Fin A.n) :
    ∀ᵐ z ∂volume.restrict (A.piece i), q.coeff (A.coord i) z ≠ 0 →
      μ.val (localParam (A.center i)) z = -(‖μ‖:ℂ) * phase (q.coeff (A.coord i) z) := by
  let a := μ.val (localParam (A.center i))
  let f := q.coeff (A.coord i)
  have hq := A.mass_integrable q i
  have hi : Integrable (fun z => ((-a z) * f z).re) (volume.restrict (A.piece i)) := by
    simpa only [neg_mul,Complex.neg_re] using A.test_integrable fin μ q i
  have bd : ∀ᵐ z ∂volume.restrict (A.piece i), ‖-a z‖ ≤ ‖μ‖ := by
    filter_upwards [ae_restrict_of_ae (Surface.Beltrami.ae_bound a)] with z hz
    rw [norm_neg]
    exact hz.trans (μ.val.norm_coe_le_norm _)
  have eq' : (∫ z in A.piece i, ((-a z) * f z).re) =
      ‖μ‖ * ∫ z in A.piece i, ‖f z‖ := by
    simpa only [neg_mul,Complex.neg_re,a,f,test,mass] using A.piece_equality fin μ q eq i
  filter_upwards [integral_phase_equality hq hi bd eq'] with z hz hn
  have e := neg_eq_iff_eq_neg.mp (hz hn)
  simpa only [a,f,neg_mul] using e


/-- The signed tensor provided by the intrinsic quadratic construction
attains the dual support bound on every packing, including zeros. -/
theorem totalTest_support (q : QuadraticDifferential P) :
    ∃ μ : tensors X, ‖μ‖ ≤ 1 ∧ A.totalTest μ q = A.totalMass q := by
  obtain ⟨m,hm⟩ := tensorOf_exists fin q (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num : (1/2:ℝ) < 1)
  let μ : tensors X := (2:ℂ) • asTensor m
  have normμ : ‖μ‖ ≤ 1 := by
    rw [show μ = (2:ℂ) • asTensor m from rfl,norm_smul,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    change 2 * ‖m.val‖ ≤ 1
    linarith [hm.1]
  refine ⟨μ,normμ,?_⟩
  unfold totalTest totalMass
  apply Finset.sum_congr rfl
  intro i _
  unfold test mass
  apply integral_congr_ae
  let e := A.coord i
  let p := localParam (A.center i)
  have ae := hm.2 p
  have sm : ∀ᵐ z : ℂ, μ.val p z = (2:ℂ) * m.val p z :=
    Lp.coeFn_smul (2:ℂ) (m.val p)
  filter_upwards [ae_restrict_of_ae ae,ae_restrict_of_ae sm,
    ae_restrict_mem (A.measurable i)] with z hz hs hp
  have inside : z ∈ e.val.target := A.inside i hp
  have ep : p.f z ∈ e.val.source := e.val.map_target inside
  have near : e.val ∘ p.f =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem inside] with w hw
    exact e.val.right_inv hw
  have der : deriv (e.val ∘ p.f) z = 1 := by rw [near.deriv_eq,deriv_id]
  have r := hz inside e ep
  change m.val p z = -((1/2:ℝ):ℂ) *
    conj (q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2) /
    (‖q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2‖:ℂ) at r
  have epz : e.val (p.f z) = z := e.val.right_inv inside
  rw [der,one_pow,mul_one,epz] at r
  have eq : μ.val p z = -phase (q.coeff e z) := by
    rw [hs,r,phase]
    push_cast
    ring
  change -(μ.val p z * q.coeff e z).re = ‖q.coeff e z‖
  rw [eq,neg_mul,phase_mul,Complex.neg_re,Complex.ofReal_re,neg_neg]


/-- The concrete packed pairing is linear in the Beltrami variable. -/
theorem totalTest_add (μ ν : tensors X) (q : QuadraticDifferential P) :
    A.totalTest (μ + ν) q = A.totalTest μ q + A.totalTest ν q := by
  unfold totalTest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold test
  rw [← integral_add (A.test_integrable fin μ q i) (A.test_integrable fin ν q i)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (Lp.coeFn_add (μ.val (localParam (A.center i))) (ν.val (localParam (A.center i))))] with z hz
  change -(((μ.val (localParam (A.center i)) + ν.val (localParam (A.center i))) : Planar) z *
    q.coeff (A.coord i) z).re = _
  simp only [hz,Pi.add_apply,add_mul,Complex.add_re]
  ring

omit [T2Space X] fin in
theorem totalTest_smul (c : ℝ) (μ : tensors X) (q : QuadraticDifferential P) :
    A.totalTest (c • μ) q = c * A.totalTest μ q := by
  unfold totalTest
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold test
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (Lp.coeFn_smul (c:ℂ) (μ.val (localParam (A.center i))))] with z hz
  rw [← algebraMap_smul ℂ c μ]
  change -((((c:ℂ) • μ.val (localParam (A.center i))) : Planar) z *
    q.coeff (A.coord i) z).re = _
  rw [hz,Pi.smul_apply,smul_eq_mul,mul_assoc]
  simp [Complex.mul_re]; ring

/-- A finite-dimensional model of the intrinsic quadratic forms,
once its L¹ norm is identified with the packed norm. The next theorem
constructs the actual Hamilton pairing rather than assuming it. -/
structure Model (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  form : Q → QuadraticDifferential P
  add : ∀ q r e z, (form (q+r)).coeff e z = (form q).coeff e z + (form r).coeff e z
  smul : ∀ (c : ℝ) q e z, (form (c • q)).coeff e z = (c:ℂ) * (form q).coeff e z
  norm_eq : ∀ q, A.totalMass (form q) = ‖q‖

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  (C : A.Model (P := P) Q)

omit [FiniteDimensional ℝ Q] in
theorem model_test_add (μ : tensors X) (q r : Q) :
    A.totalTest μ (C.form (q+r)) = A.totalTest μ (C.form q) + A.totalTest μ (C.form r) := by
  unfold totalTest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold test
  rw [← integral_add (A.test_integrable fin μ (C.form q) i) (A.test_integrable fin μ (C.form r) i)]
  congr 1
  funext z
  rw [C.add,mul_add,Complex.add_re]
  ring

omit [T2Space X] fin [FiniteDimensional ℝ Q] in
theorem model_test_smul (μ : tensors X) (c : ℝ) (q : Q) :
    A.totalTest μ (C.form (c • q)) = c * A.totalTest μ (C.form q) := by
  unfold totalTest
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold test
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [C.smul,mul_left_comm]
  simp [Complex.mul_re]; ring

/-- The integral test gives the dual pairing with exactly the required
operator bound and sharp support. Finite dimensionality is only used
to package real covectors as continuous linear maps. -/
def pairing : Pairing (tensors X) Q := by
  let L (μ : tensors X) : Q →ₗ[ℝ] ℝ :=
    { toFun := fun q => A.totalTest μ (C.form q)
      map_add' := A.model_test_add fin C μ
      map_smul' := A.model_test_smul C μ }
  let B (μ : tensors X) : Q →L[ℝ] ℝ := (L μ).toContinuousLinearMap
  refine {
    eval := {toFun := B,map_add' := ?_,map_smul' := ?_}
    bound := fun μ q => ?_
    support := fun q => ?_ }
  · intro μ ν
    ext q
    exact A.totalTest_add fin μ ν (C.form q)
  · intro c μ
    ext q
    exact A.totalTest_smul c μ (C.form q)
  · change |A.totalTest μ (C.form q)| ≤ _
    rw [← C.norm_eq q]
    exact A.totalTest_bound fin μ (C.form q)
  · obtain ⟨μ,hm,e⟩ := A.totalTest_support fin (C.form q)
    exact ⟨μ,hm,e.trans (C.norm_eq q)⟩

end PreferredPacking
end Teichmuller.Gardiner
end
