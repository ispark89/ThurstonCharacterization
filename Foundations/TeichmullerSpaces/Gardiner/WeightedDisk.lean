/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.HolomorphicArea
@[expose] public section
open Set Filter Topology MeasureTheory Metric Real
noncomputable section
namespace Teichmuller.Gardiner

def weightedDisk (f : ℂ → ℂ) (z : ℂ) := (1 - ‖z‖^2)^2 • f z

theorem weighted_disk_inner (f : ℂ → ℂ) (hol : DifferentiableOn ℂ f (ball 0 1))
    (L : ℂ →L[ℝ] ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (∫ z in ball (0:ℂ) r, L (weightedDisk f z)) =
      Real.pi/3 * (1-(1-r^2)^3) * L (f 0) := by
  have sub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  have co := hol.continuousOn.mono sub
  have cont : ContinuousOn (fun z => L (weightedDisk f z)) (closedBall 0 r) :=
    L.continuous.comp_continuousOn ((by fun_prop : Continuous (fun z : ℂ => (1 - ‖z‖^2)^2)).continuousOn.smul co)
  rw [disk_polar _ _ hr.1 cont]
  let g (t : ℝ) := t * ((1-t^2)^2 * (2 * Real.pi * L (f 0)))
  trans ∫ t in Ioo 0 r, g t
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have s : closedBall (0:ℂ) t ⊆ ball 0 1 := closedBall_subset_ball (ht.2.trans hr.2)
    have d : DiffContOnCl ℂ f (ball 0 |t|) := by
      rw [abs_of_pos ht.1]
      refine ⟨hol.mono (ball_subset_closedBall.trans s),?_⟩
      rw [closure_ball _ ht.1.ne']
      exact hol.continuousOn.mono s
    have avg := d.circleAverage
    rw [circleAverage_eq_integral_add (-Real.pi),
      intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 t θ)),
      show 2 * Real.pi + -Real.pi = Real.pi by ring,zero_add,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at avg
    have eq := congrArg L avg
    rw [map_smul,smul_eq_mul,inv_mul_eq_div,div_eq_iff (by positivity : 2*Real.pi ≠ 0)] at eq
    have con : Continuous (fun θ => f (circleMap 0 t θ)) := by
      apply (hol.continuousOn.mono s).comp_continuous (by fun_prop)
      intro θ
      rw [mem_closedBall,mem_sphere.mp (circleMap_mem_sphere' 0 t θ),abs_of_pos ht.1]
    have int : IntegrableOn (fun θ => f (circleMap 0 t θ)) (Ioo (-Real.pi) Real.pi) :=
      con.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    dsimp only [g]
    congr 1
    rw [mul_comm (2*Real.pi),← eq,← L.integral_comp_comm int,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ _
    simp only [weightedDisk,map_smul,smul_eq_mul,norm_circleMap_zero,abs_of_pos ht.1]
  · rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.1.le]
    let G (t : ℝ) := Real.pi/3 * (1-(1-t^2)^3) * L (f 0)
    have der (t : ℝ) : HasDerivAt G (g t) t := by
      unfold G g
      convert (((((hasDerivAt_id' t).pow 2).const_sub 1).pow 3).const_sub 1 |>.const_mul (Real.pi/3) |>.mul_const (L (f 0))) using 1
      simp only [Pi.pow_apply]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (by unfold g; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [G]

theorem weighted_disk (f : ℂ → ℂ) (hol : DifferentiableOn ℂ f (ball 0 1))
    (hf : IntegrableOn (weightedDisk f) (ball 0 1)) :
    (∫ z in ball (0:ℂ) 1, weightedDisk f z) = (Real.pi/3 : ℝ) • f 0 := by
  obtain ⟨r,mono,hr,lim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0:ℝ) < 1)
  have union : (⋃ n, ball (0:ℂ) (r n)) = ball 0 1 := by
    refine Subset.antisymm (iUnion_subset fun i => ball_subset_ball (hr i).2.le) ?_
    intro z hz
    obtain ⟨i,hi⟩ := (lim.eventually (lt_mem_nhds (mem_ball.mp hz))).exists
    exact mem_iUnion.mpr ⟨i,mem_ball.mpr hi⟩
  have aux (L : ℂ →L[ℝ] ℝ) :
      L (∫ z in ball (0:ℂ) 1, weightedDisk f z) = L ((Real.pi/3 : ℝ) • f 0) := by
    rw [← L.integral_comp_comm hf,map_smul,smul_eq_mul]
    have int : IntegrableOn (fun z => L (weightedDisk f z)) (⋃ i, ball (0:ℂ) (r i)) := by
      rw [union]
      exact L.integrable_comp hf
    have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball)
      (fun _ _ h => ball_subset_ball (mono.monotone h)) int
    rw [union] at h
    apply tendsto_nhds_unique h
    simp_rw [weighted_disk_inner f hol L (hr _)]
    have c : Continuous (fun t : ℝ => Real.pi/3 * (1-(1-t^2)^3) * L (f 0)) := by fun_prop
    simpa [Function.comp_def] using (c.tendsto 1).comp lim
  exact Complex.ext (aux Complex.reCLM) (aux Complex.imCLM)

end Teichmuller.Gardiner
end
