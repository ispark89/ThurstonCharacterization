/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.FiniteMove

@[expose] public section
/-! # Local sections for configurations of labelled points on the sphere

Move finitely many points affinely in a complex parameter by Lipschitz
tents on the plane. The support stays in a fixed compact set. The sum
of the displacements controls global invertibility. -/
open Surface Thurston Thurston.Sphere Set Filter Topology Metric
open scoped Thurston.Sphere OnePoint Manifold NNReal
noncomputable section
namespace Surface.Tent

variable {ι : Type} [Fintype ι] {p : ι → ℂ} {R : ℝ} {d : ι → ℂ}

def size (d : ι → ℂ) : ℝ := ∑ i, ‖d i‖

theorem cont_size : Continuous (size (ι := ι)) := by
  unfold size
  fun_prop

theorem positive_radius (sm : size d < R) : 0 < R :=
  lt_of_le_of_lt (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) sm

theorem radius (hp : Function.Injective p) :
    ∃ R : ℝ, 0 < R ∧ ∀ i j, i ≠ j → R ≤ dist (p i) (p j) := by
  have h : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ i j, i ≠ j → r ≤ dist (p i) (p j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    filter_upwards [gt_mem_nhds (dist_pos.mpr (hp.ne e))] with r hr using fun _ => hr.le
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (pos.and (h.filter_mono nhdsWithin_le_nhds)).exists

def tent (R : ℝ) (p z : ℂ) : ℝ := max (R - dist z p) 0

def plane (p : ι → ℂ) (R : ℝ) (d : ι → ℂ) (z : ℂ) : ℂ :=
  z + ∑ i, tent R (p i) z • (R⁻¹ • d i)

theorem invertible (p : ι → ℂ) (sm : size d < R) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = plane p R d z := by
  have hr := positive_radius sm
  let k := (⟨R⁻¹ * size d, mul_nonneg (inv_nonneg.mpr hr.le)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))⟩ : ℝ≥0)
  have small : k < 1 := by
    change R⁻¹ * size d < 1
    rwa [inv_mul_lt_iff₀ hr, mul_one]
  have near : ApproximatesLinearOn (plane p R d)
      ((ContinuousLinearEquiv.refl ℝ ℂ) : ℂ →L[ℝ] ℂ) univ k := by
    intro z _ w _
    change ‖plane p R d z - plane p R d w - (z - w)‖ ≤ R⁻¹ * size d * ‖z - w‖
    rw [plane,plane,add_sub_add_comm,add_sub_cancel_left,← Finset.sum_sub_distrib,
      size,Finset.mul_sum,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have lip : LipschitzWith 1 (tent R (p i)) := by
      apply LipschitzWith.max_const
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul]
      exact (abs_dist_sub_le y x _).trans_eq (dist_comm y x)
    have bound := lip.dist_le_mul z w
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at bound
    rw [← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),mul_comm]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  exact ⟨near.toHomeomorph _ (Or.inr (by simpa using! small)),fun _ => rfl⟩

open scoped Classical in
def maps (p : ι → ℂ) (R : ℝ) (d : ι → ℂ) : Y ≃ₜ Y :=
  if h : size d < R then (invertible p h).choose.onePointCongr else Homeomorph.refl _

theorem infinity (p : ι → ℂ) (R : ℝ) (d : ι → ℂ) : maps p R d ∞ = ∞ := by
  unfold maps
  split <;> rfl

theorem affine (p : ι → ℂ) (sm : size d < R) (z : ℂ) :
    maps p R d z = ((plane p R d z) : Y) := by
  rw [maps,dite_eq_left sm]
  exact congrArg OnePoint.some ((invertible p sm).choose_spec z)

theorem zero (p : ι → ℂ) (R : ℝ) : maps p R 0 = Homeomorph.refl Y := by
  by_cases sm : size (0 : ι → ℂ) < R
  · ext x
    induction x using OnePoint.rec with
    | infty => exact infinity _ _ _
    | coe z => rw [affine p sm]; simp [plane]
  · rw [maps,dite_eq_right sm]

theorem place (sep : ∀ i j, i ≠ j → R ≤ dist (p i) (p j)) (sm : size d < R) (i : ι) :
    maps p R d (p i) = ((p i + d i : ℂ):Y) := by
  rw [affine p sm,plane,Finset.sum_eq_single i]
  · have hr := positive_radius sm
    simp [tent,max_eq_left hr.le,hr.ne']
  · intro j _ ne
    rw [tent,max_eq_right (sub_nonpos.mpr (sep i j ne.symm)),zero_smul]
  · simp

def outside (p : ι → ℂ) (R : ℝ) : Set Y :=
  (OnePoint.some '' ⋃ i, closedBall (p i) R)ᶜ

theorem open_outside (p : ι → ℂ) (R : ℝ) : IsOpen (outside p R) :=
  ((isCompact_iUnion fun i => isCompact_closedBall (p i) R).image
    OnePoint.continuous_coe).isClosed.isOpen_compl

omit [Fintype ι] in
theorem infinity_outside (p : ι → ℂ) (R : ℝ) : ∞ ∈ outside p R := by
  rintro ⟨z,_,hz⟩
  exact OnePoint.coe_ne_infty _ hz

theorem fixed {x : Y} (hx : x ∈ outside p R) (d : ι → ℂ) : maps p R d x = x := by
  induction x using OnePoint.rec with
  | infty => exact infinity _ _ _
  | coe z =>
    by_cases sm : size d < R
    · rw [affine p sm,plane]
      have h (i : ι) : tent R (p i) z = 0 := by
        have ne : ¬dist z (p i) ≤ R := fun e => hx ⟨z,mem_iUnion.mpr ⟨i,mem_closedBall.mpr e⟩,rfl⟩
        exact max_eq_right (sub_nonpos.mpr (le_of_not_ge ne))
      simp [h]
    · rw [maps,dite_eq_right sm]; rfl

theorem positive (p : ι → ℂ) (R : ℝ) (d : ι → ℂ) : PositiveMarking (maps p R d) := by
  obtain ⟨z,hz⟩ := OnePoint.denseRange_coe.exists_mem_open (open_outside p R)
    ⟨_,infinity_outside p R⟩
  exact (Position.positive_of_fixed _ z
    (((open_outside p R).eventually_mem hz).mono fun _ h => fixed h d)).marking


theorem hol (p : ι → ℂ) (sm : size d < R) (x : Y) :
    MDifferentiableAt 𝓘(ℂ, ι → ℂ) 𝓘(ℂ) (fun e => maps p R e x) d := by
  induction x using OnePoint.rec with
  | infty =>
    simp only [infinity]
    exact mdifferentiableAt_const
  | coe z =>
    have diff : Differentiable ℂ (fun e => plane p R e z) := by
      simp only [plane,Complex.real_smul]
      fun_prop
    have da := mdifferentiable_chart (I := 𝓘(ℂ)) (plane p R d z : Y)
    have inv := da.mdifferentiableAt_symm ((chartAt ℂ (plane p R d z : Y)).map_source (mem_chart_source ℂ _))
    rw [chart_coe,south_coe] at inv
    refine (inv.comp d diff.mdifferentiable.mdifferentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [cont_size.continuousAt.eventually (gt_mem_nhds sm)] with e he
    exact affine _ he _

theorem joint (p : ι → ℂ) {R : ℝ} {T : Type} [TopologicalSpace T] {d : T → ι → ℂ}
    (hd : Continuous d) (sm : ∀ t, size (d t) < R) :
    Continuous (fun z : T × Y => maps p R (d z.1) z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  induction x using OnePoint.rec with
  | infty =>
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      ((open_outside p R).eventually_mem (infinity_outside p R))] with z hz
    exact fixed hz _
  | coe w =>
    have sw : (w : Y) ∈ south.source := by rw [south_source]; exact OnePoint.coe_ne_infty _
    have ca : ContinuousAt (fun z : T × Y => plane p R (d z.1) (south z.2)) (t,(w : Y)) := by
      have cc : ContinuousAt (fun z : T × Y => south z.2) (t,(w : Y)) :=
        (south.continuousAt sw).comp (f := Prod.snd) continuous_snd.continuousAt
      have h : Continuous (fun z : T × ℂ => plane p R (d z.1) z.2) := by
        unfold plane tent
        fun_prop
      exact h.continuousAt.comp (continuous_fst.continuousAt.prodMk_nhds cc)
    apply (OnePoint.continuous_coe.continuousAt.comp ca).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (south.open_source.eventually_mem sw)]
      with z hz
    obtain ⟨u,hu⟩ := OnePoint.ne_infty_iff_exists.mp (show z.2 ≠ ∞ by
      change z.2 ∈ south.source at hz; rwa [south_source] at hz)
    change maps p R (d z.1) z.2 = ((plane p R (d z.1) (south z.2)) : Y)
    rw [← hu,south_coe,affine p (sm _)]

end Surface.Tent
end
