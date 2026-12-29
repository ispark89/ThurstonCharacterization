/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.WeakDisks
public import Foundations.Quasiconformal.Beltrami.BeltramiCoeff
public import Foundations.Quasiconformal.Tensor.SurfaceEquation

@[expose] public section
open Surface Surface.FiniteType
/-! # Testing local Beltrami coefficients by area averages

The norm on the bounded product of L∞ spaces is detected by scalar
averages in one parameter chart at a time. A single neighborhood for the
tests is required. No common pointwise representative is needed.
-/
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace Quasiconformal.Tensor

private theorem on_set (a : Planar) {s : Set ℂ} (hs : volume s < ∞) :
    IntegrableOn a s volume :=
  Integrable.mono' (integrableOn_const (C := ‖a‖) hs.ne)
    (Lp.aestronglyMeasurable a).restrict (ae_restrict_of_ae (Surface.Beltrami.ae_bound a))

private theorem avg_le (f : Planar) (s : Set ℂ) (pos : 0 < volume s)
    (fin : volume s < ∞) : ‖(volume.real s)⁻¹ • ∫ z in s, f z‖ ≤ ‖f‖ := by
  have p : 0 < volume.real s := ENNReal.toReal_pos pos.ne' fin.ne
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    inv_mul_le_iff₀ p,mul_comm]
  exact norm_setIntegral_le_of_norm_le_const_ae fin
    (ae_restrict_of_ae (Surface.Beltrami.ae_bound f))

/-- Average of a planar coefficient on one measurable set. -/
def average (s : Set ℂ) (pos : 0 < volume s) (fin : volume s < ∞) :
    Planar →L[ℂ] ℂ :=
  let L : Planar →ₗ[ℂ] ℂ := {
    toFun := fun f => (volume.real s)⁻¹ • ∫ z in s, f z
    map_add' := by
      intro a b
      have e : ∫ z in s, (a+b) z = ∫ z in s, a z + b z :=
        integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add a b))
      rw [e, integral_add (on_set _ fin) (on_set _ fin), smul_add]
    map_smul' := by
      intro c a
      have e : ∫ z in s, (c • a) z = ∫ z in s, c • a z :=
        integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c a))
      rw [e,integral_smul,RingHom.id_apply,smul_comm] }
  L.mkContinuous 1 (fun f => by
    rw [one_mul]
    exact avg_le f s pos fin)

/-- The essential supremum can be recovered from scalar averages. -/
theorem norm_le_of_averages (f : Planar) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, MeasurableSet s → ∀ pos fin, ‖average s pos fin f‖ ≤ c) :
    ‖f‖ ≤ c := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  let ε := (d - c) / 2
  have ep : 0 < ε := by unfold ε; linarith
  let a := TopologicalSpace.denseSeq ℂ
  let S (n : ℕ) := f ⁻¹' Metric.ball (a n) ε
  have full : ∀ᵐ z : ℂ, ∀ n, z ∈ S n → 0 < volume (S n) := by
    apply ae_all_iff.mpr
    intro n
    by_cases e : volume (S n) = 0
    · rw [ae_iff]
      simp [e]
    · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr e
  apply Lp.norm_le_of_ae_bound_top (hc.trans hd.le)
  filter_upwards [full] with z hz
  obtain ⟨n,hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt (f z) ep
  have ms : MeasurableSet (S n) :=
    (Lp.stronglyMeasurable f).measurable Metric.isOpen_ball.measurableSet
  obtain ⟨s,ms',sub,pos,fin⟩ := Measure.exists_subset_measure_lt_top ms (hz n (Metric.mem_ball.mpr hn))
  have p : 0 < volume.real s := ENNReal.toReal_pos pos.ne' fin.ne
  have err : ‖average s pos fin f - a n‖ ≤ ε := by
    have e : average s pos fin f - a n = (volume.real s)⁻¹ • ∫ w in s, f w - a n := by
      rw [integral_sub (on_set _ fin) (integrableOn_const fin.ne),setIntegral_const,smul_sub,
        inv_smul_smul₀ p.ne']
      rfl
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_comm]
    apply norm_setIntegral_le_of_norm_le_const fin
    intro w hw
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp (sub hw)).le
  have nb := norm_le_norm_add_norm_sub (average s pos fin f) (a n)
  have qb : ‖f z - a n‖ < ε := by rwa [← dist_eq_norm]
  unfold ε at err qb
  linarith [norm_le_norm_sub_add (f z) (a n),h s ms' pos fin]

variable {X E : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private def probes (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Set (Ambient X →L[ℂ] ℂ) :=
  {L | ∃ (p : Param X) (s : Set ℂ), MeasurableSet s ∧ ∃ pos fin,
    L = (average s pos fin).comp (BoundedContinuousFunction.evalCLM ℂ p)}

private theorem norming (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    WeakDisks.Norming (probes X) := by
  constructor
  · rintro L ⟨p,s,_,pos,fin,rfl⟩
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    exact (avg_le (a p) s pos fin).trans (a.norm_coe_le_norm p)
  intro a c hc h
  apply (BoundedContinuousFunction.norm_le hc).mpr
  intro p
  exact norm_le_of_averages (a p) hc fun s hs pos fin =>
    h _ ⟨p,s,hs,pos,fin,rfl⟩

/-- Only integrals in one local chart along one complex line are tested. -/
def AverageFamily (t : E) (m : E → Ball X) : Prop :=
  ∃ U : Set E, IsOpen U ∧ t ∈ U ∧
    ∀ (y v : E) (w : ℂ), y + w • v ∈ U →
      ∀ (p : Param X) (s : Set ℂ), MeasurableSet s →
        ∀ pos fin, DifferentiableAt ℂ (fun z : ℂ => average s pos fin ((m (y + z • v)).val p)) w

theorem family_iff_averages (t : E) (m : E → Ball X) :
    Family t m ↔ AverageFamily t m := by
  constructor
  · intro h
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp h
    refine ⟨U,op,mem,?_⟩
    intro y v w hw p s _ pos fin
    let L : Ambient X →L[ℂ] ℂ :=
      (average s pos fin).comp (BoundedContinuousFunction.evalCLM ℂ p)
    have q : DifferentiableAt ℂ (fun z : ℂ => y + z • v) w := by fun_prop
    exact L.differentiableAt.comp w ((sub hw).comp (f := fun z : ℂ => y + z • v) w q)
  rintro ⟨U,op,mem,h⟩
  filter_upwards [op.eventually_mem mem] with x hx
  apply WeakDisks.differentiableAt (norming X) (fun z => (m z).property.2.le) op _ hx
  rintro y v w hw L ⟨p,s,hs,pos,fin,rfl⟩
  exact h y v w hw p s hs pos fin

end Quasiconformal.Tensor
end
