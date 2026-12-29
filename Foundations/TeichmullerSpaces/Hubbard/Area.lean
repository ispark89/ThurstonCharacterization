/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Hubbard's area argument

Hubbard, *Teichmüller Theory and Applications to Geometry, Topology, and
Dynamics*, vol. 1, §5.3, Lemma 5.3.9 and (5.3.14).

The source area measure is normalized to mass one. The geometric input is a
family of finite decompositions with lower bounds on the mean horizontal
speed. Boundaries may overlap on null sets. Neither the decompositions nor
the number of rectangles need to be fixed as the error tends to zero.

Here `h` denotes horizontal speed, `n` the operator norm of the differential,
and `J` its Jacobian, all in natural coordinates. The conclusion at equality
is differential rigidity almost everywhere.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Teichmuller.Hubbard

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {h n J : X → ℝ} {ε K L : ℝ}

/-- Local length estimates in integral form. Cylinders have no endpoint
error. Writing the estimates without division also allows null pieces. -/
structure HorizontalPartition (μ : Measure X) (h : X → ℝ) (ε : ℝ) where
  ι : Type
  [finite : Fintype ι]
  piece : ι → Set X
  cylinder : ι → Bool
  measurable : ∀ i, NullMeasurableSet (piece i) μ
  disjoint : Pairwise fun i j => AEDisjoint μ (piece i) (piece j)
  cover : (⋃ i, piece i) =ᵐ[μ] univ
  lower : ∀ i, μ.real (piece i) * (if cylinder i then 1 else 1 - ε) ≤
    ∫ x in piece i, h x ∂μ

attribute [instance] HorizontalPartition.finite

/-- Partitions at arbitrarily small positive errors. -/
def ArbitrarilyFine (μ : Measure X) (h : X → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ Nonempty (HorizontalPartition μ h ε)

namespace HorizontalPartition
variable (P : HorizontalPartition μ h ε)

def rate (i : P.ι) : ℝ := if P.cylinder i then 1 else 1 - ε

theorem rate_bounds (he : 0 ≤ ε) (i : P.ι) : 1 - ε ≤ P.rate i ∧ P.rate i ≤ 1 := by
  unfold rate
  split <;> constructor <;> linarith

theorem split_integral {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in P.piece i, f x ∂μ := by
  rw [← setIntegral_univ,← setIntegral_congr_set P.cover,
    integral_iUnion_ae P.measurable P.disjoint hf.integrableOn,tsum_fintype]

variable [IsProbabilityMeasure μ]

theorem total_area : (∑ i, μ.real (P.piece i)) = 1 := by
  have e := P.split_integral (integrable_const (1 : ℝ))
  simp only [integral_const,smul_eq_mul,mul_one] at e
  simpa [Measure.real] using e.symm

include P in
/-- On a positive-area piece the lower bound is strictly positive. Thus
Lean's zero value for integrals of nonintegrable functions cannot occur. -/
theorem integrable (he : ε < 1) : Integrable h μ := by
  have hint : IntegrableOn h (⋃ i, P.piece i) μ := by
    refine integrableOn_finite_iUnion.mpr (fun i => ?_)
    by_cases z : μ (P.piece i) = 0
    · unfold IntegrableOn
      rw [Measure.restrict_eq_zero.mpr z]
      exact integrable_zero_measure
    have area : 0 < μ.real (P.piece i) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z))
    have rate_pos : 0 < P.rate i := by unfold rate; split <;> linarith
    have pos : 0 < ∫ x in P.piece i, h x ∂μ :=
      (mul_pos area rate_pos).trans_le (P.lower i)
    by_contra bad
    exact pos.ne' (integral_undef bad)
  unfold IntegrableOn at hint
  rwa [Measure.restrict_congr_set P.cover,Measure.restrict_univ] at hint

include P in
theorem horizontal_bound (he : 0 ≤ ε) (lt : ε < 1) : 1 - ε ≤ ∫ x, h x ∂μ := by
  rw [P.split_integral (P.integrable lt)]
  calc
    _ = ∑ i, μ.real (P.piece i) * (1 - ε) := by
      rw [← Finset.sum_mul,P.total_area,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (P.rate_bounds he i).1 measureReal_nonneg).trans (P.lower i)

end HorizontalPartition

variable [IsProbabilityMeasure μ]

theorem ArbitrarilyFine.horizontal (pieces : ArbitrarilyFine μ h) :
    Integrable h μ ∧ 1 ≤ ∫ x, h x ∂μ := by
  constructor
  · obtain ⟨ε,_,he,⟨P⟩⟩ := pieces 1 one_pos
    exact P.integrable he
  · apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨ε,he,small,⟨P⟩⟩ := pieces (min δ 1) (lt_min hd one_pos)
    obtain ⟨hδ,h1⟩ := lt_min_iff.mp small
    linarith [P.horizontal_bound he.le h1]

omit [IsProbabilityMeasure μ] in
private theorem integrable_jacobian (hK : 0 < K) (area : (∫ x, J x ∂μ) = 1 / K) :
    Integrable J μ := by
  by_contra bad
  exact (one_div_pos.mpr hK).ne (area.symm.trans (integral_undef bad)).symm

/-- The global supporting line to the square at one gives a single defect
whose vanishing forces all three equality conditions simultaneously. -/
theorem area_rigidity (hK : 0 < K) (area : (∫ x, J x ∂μ) = 1 / K)
    (hn : h ≤ᵐ[μ] n) (qc : ∀ᵐ x ∂μ, n x ^ 2 ≤ L * J x)
    (ih : Integrable h μ) (avg : 1 ≤ ∫ x, h x ∂μ) :
    K ≤ L ∧ (L = K → ∀ᵐ x ∂μ, h x = 1 ∧ n x = 1 ∧ n x ^ 2 = K * J x) := by
  let D := fun x => (L * J x + 1) - 2 * h x
  have ij := integrable_jacobian hK area
  have ip : Integrable (fun x => L * J x + 1) μ :=
    (ij.const_mul L).add (integrable_const 1)
  have id : Integrable D μ := ip.sub (ih.const_mul 2)
  have nonneg : 0 ≤ᵐ[μ] D := by
    filter_upwards [hn,qc] with x le bound
    change 0 ≤ L * J x + 1 - 2 * h x
    nlinarith [sq_nonneg (n x - 1)]
  have formula : (∫ x, D x ∂μ) = L / K + 1 - 2 * ∫ x, h x ∂μ := by
    unfold D
    rw [integral_sub ip (ih.const_mul 2),
      integral_add (ij.const_mul L) (integrable_const (1 : ℝ)),integral_const_mul,
      integral_const_mul,area,integral_const]
    simp [Measure.real,div_eq_mul_inv]
  have lb := integral_nonneg_of_ae nonneg
  constructor
  · have le : 1 ≤ L / K := by linarith
    simpa using (le_div_iff₀ hK).mp le
  · intro e
    have eq : (∫ x, D x ∂μ) = 0 := by
      rw [e,div_self hK.ne'] at formula
      linarith
    have zero := (integral_eq_zero_iff_of_nonneg_ae nonneg id).mp eq
    filter_upwards [hn,qc,zero] with x le bound z
    change L * J x + 1 - 2 * h x = 0 at z
    have nsq : (n x - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (n x - 1)]
    have ne := sub_eq_zero.mp (sq_eq_zero_iff.mp nsq)
    rw [ne] at le bound
    have he : h x = 1 := by linarith
    exact ⟨he,ne,by rw [ne,← e]; linarith⟩

/-- Extremality and the differential conclusion at equality. The horizontal
lower bounds imply integrability on a finite decomposition. The proof does
not need to assume the operator norm integrable a priori. -/
theorem extremality (hK : 0 < K) (area : (∫ x, J x ∂μ) = 1 / K)
    (speed : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ n x)
    (qc : ∀ᵐ x ∂μ, n x ^ 2 ≤ L * J x)
    (pieces : ArbitrarilyFine μ h) :
    K ≤ L ∧ (L = K → ∀ᵐ x ∂μ, h x = 1 ∧ n x = 1 ∧ n x ^ 2 = K * J x) := by
  obtain ⟨ih,avg⟩ := pieces.horizontal
  exact area_rigidity hK area (speed.mono fun _ hx => hx.2) qc ih avg

namespace HorizontalPartition

variable (P : HorizontalPartition μ h ε)

/-- Mean of a function on a piece, with value zero on a null piece. -/
def mean (g : X → ℝ) (i : P.ι) : ℝ :=
  (∫ x in P.piece i, g x ∂μ) / μ.real (P.piece i)

theorem area_mul_mean (g : X → ℝ) (i : P.ι) :
    μ.real (P.piece i) * P.mean g i = ∫ x in P.piece i, g x ∂μ := by
  by_cases e : μ.real (P.piece i) = 0
  · have z := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp e
    rw [e,zero_mul,Measure.restrict_eq_zero.mpr z,integral_zero_measure]
  · exact mul_div_cancel₀ _ e

/-- Local Cauchy–Schwarz, including the exact variance term. -/
theorem variance (i : P.ι) (hn : Integrable n μ)
    (hn2 : Integrable (fun x => n x ^ 2) μ) :
    (∫ x in P.piece i, n x ^ 2 ∂μ) =
      μ.real (P.piece i) * (P.mean n i) ^ 2 +
      ∫ x in P.piece i, (n x - P.mean n i) ^ 2 ∂μ := by
  let r := P.mean n i
  have form : (fun x => (n x - P.mean n i) ^ 2) =
      (fun x => (n x ^ 2 + r ^ 2) - 2 * r * n x) := by
    funext x
    unfold r
    ring
  have ip : Integrable (fun x => n x ^ 2 + r ^ 2) (μ.restrict (P.piece i)) :=
    hn2.restrict.add (integrable_const _)
  rw [form,integral_sub ip (hn.restrict.const_mul (2*r)),
    integral_add hn2.restrict (integrable_const _),setIntegral_const,smul_eq_mul,
    integral_const_mul,← P.area_mul_mean n i]
  unfold r
  ring

/-- The lower estimate of Lemma 5.3.9 for the operator norm follows from
the corresponding lower estimate for horizontal speed on each piece. -/
theorem norm_bound (lt : ε < 1) (hn : Integrable n μ) (le : h ≤ᵐ[μ] n) (i : P.ι) :
    μ.real (P.piece i) * P.rate i ≤ ∫ x in P.piece i, n x ∂μ :=
  (P.lower i).trans (integral_mono_ae (P.integrable lt).restrict hn.restrict
    (ae_restrict_of_ae le))

/-- Hubbard (5.3.14), multiplied through by the competitor dilatation `L`.
The first sum is the sum of the cylinder areas plus the rectangle areas
weighted by `(1 - ε)²`. The second sum retains the actual means. -/
theorem energy_chain (hK : 0 < K) (area : (∫ x, J x ∂μ) = 1 / K)
    (lt : ε < 1) (hn : AEMeasurable n μ) (le : h ≤ᵐ[μ] n)
    (qc : ∀ᵐ x ∂μ, n x ^ 2 ≤ L * J x) :
    (∑ i, μ.real (P.piece i) * P.rate i ^ 2) ≤
      (∑ i, μ.real (P.piece i) * P.mean n i ^ 2) ∧
    (∑ i, μ.real (P.piece i) * P.mean n i ^ 2) ≤ (∫ x, n x ^ 2 ∂μ) ∧
    (∫ x, n x ^ 2 ∂μ) ≤ L / K := by
  have ij := (integrable_jacobian hK area).const_mul L
  have in2 : Integrable (fun x => n x ^ 2) μ := by
    apply ij.mono' (hn.pow_const 2).aestronglyMeasurable
    filter_upwards [qc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  have int : Integrable n μ := by
    apply (in2.add (integrable_const (1 : ℝ))).mono' hn.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    change |n x| ≤ n x ^ 2 + 1
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (n x + 1)],
      by nlinarith [sq_nonneg (n x - 1)]⟩
  refine ⟨Finset.sum_le_sum (fun i _ => ?_),?_,?_⟩
  · by_cases e : μ.real (P.piece i) = 0
    · simp [e]
    have a : 0 < μ.real (P.piece i) := lt_of_le_of_ne measureReal_nonneg (Ne.symm e)
    have lower := P.norm_bound lt int le i
    rw [← P.area_mul_mean n i] at lower
    have r : 0 ≤ P.rate i := by unfold rate; split <;> linarith
    have m := le_of_mul_le_mul_left lower a
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ r (r.trans m)).mpr m) a.le
  · rw [P.split_integral in2]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [P.variance i int in2]
    exact le_add_of_nonneg_right (integral_nonneg (fun x => sq_nonneg _))
  · have e := integral_mono_ae in2 ij qc
    rw [integral_const_mul,area,mul_one_div] at e
    exact e

end HorizontalPartition

/-- Passing to the limit in (5.3.14). The estimate uses only the total mass,
so no convergence of the pieces or of the cylinder areas is required. -/
theorem ArbitrarilyFine.energy_limit (pieces : ArbitrarilyFine μ h)
    (hK : 0 < K) (area : (∫ x, J x ∂μ) = 1 / K)
    (hn : AEMeasurable n μ) (le : h ≤ᵐ[μ] n)
    (qc : ∀ᵐ x ∂μ, n x ^ 2 ≤ L * J x) :
    1 ≤ (∫ x, n x ^ 2 ∂μ) ∧ (∫ x, n x ^ 2 ∂μ) ≤ L / K ∧ K ≤ L := by
  have lower : 1 ≤ ∫ x, n x ^ 2 ∂μ := by
    apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨ε,he,small,⟨P⟩⟩ := pieces (min (δ/2) 1) (lt_min (half_pos hd) one_pos)
    obtain ⟨hδ,h1⟩ := lt_min_iff.mp small
    obtain ⟨a,b,_⟩ := P.energy_chain hK area h1 hn le qc
    have bound : (1 - ε)^2 ≤ ∫ x, n x ^ 2 ∂μ := by
      refine le_trans ?_ (a.trans b)
      calc
        _ = ∑ i, μ.real (P.piece i) * (1 - ε)^2 := by
          rw [← Finset.sum_mul,P.total_area,one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
          have r := (P.rate_bounds he.le i).1
          have e := sub_nonneg.mpr h1.le
          exact (sq_le_sq₀ e (e.trans r)).mpr r
    nlinarith [sq_nonneg ε]
  obtain ⟨ε,_,he,⟨P⟩⟩ := pieces 1 one_pos
  have upper := (P.energy_chain hK area he hn le qc).2.2
  exact ⟨lower,upper,by simpa using (le_div_iff₀ hK).mp (lower.trans upper)⟩

end Teichmuller.Hubbard
