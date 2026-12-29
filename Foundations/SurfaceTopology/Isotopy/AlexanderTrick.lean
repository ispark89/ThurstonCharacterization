/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Isotopy.IsotopyExtension

@[expose] public section
open Surface.Curves
/-! # Alexander trick for a disk-supported plane homeomorphism

The support shrinks to a point. A uniform bound on displacement
proves joint continuity at time zero, including the center of the disk.
-/
open Set Function Filter Topology Complex
open scoped unitInterval
noncomputable section
namespace Surface.Isotopy

/-- A plane homeomorphism equal to the identity at and outside the unit
circle is ambient isotopic to the identity with support inside the disk.
At time t the support lies in the disk of radius t. -/
theorem alexander_plane_relative_center (e : ℂ ≃ₜ ℂ) (fix : ∀ z : ℂ, 1 ≤ ‖z‖ → e z = z) :
    ∃ H : ContinuousMap (I × ℂ) ℂ, (∀ z, H (0,z) = z) ∧
      (∀ z, H (1,z) = e z) ∧ (∀ (t : I) (z : ℂ), (t:ℝ) ≤ ‖z‖ → H (t,z) = z) ∧
      (∀ t : I, IsHomeomorph (fun z => H (t,z))) ∧
      (e 0 = 0 → ∀ t : I, H (t,0) = 0) := by
  obtain ⟨B,hB⟩ := (((isCompact_closedBall (0:ℂ) 1).image
    (e.continuous.sub continuous_id)).isBounded.exists_norm_le)
  let M := max B 0
  have bd (z : ℂ) : ‖e z-z‖ ≤ M := by
    by_cases h : ‖z‖ ≤ 1
    · exact (hB _ ⟨z,by simpa [Metric.mem_closedBall,dist_zero_right] using h,rfl⟩).trans
        (le_max_left _ _)
    · rw [fix _ (le_of_not_ge h),sub_self,norm_zero]
      exact le_max_right _ _
  let K (p : I × ℂ) : ℂ := if (p.1:ℝ) = 0 then p.2
    else ((p.1:ℝ):ℂ)*e (p.2/((p.1:ℝ):ℂ))
  have onzero (z : ℂ) : K (0,z) = z := by simp [K]
  have disp (p : I × ℂ) : ‖K p-p.2‖ ≤ (p.1:ℝ)*M := by
    by_cases h : (p.1:ℝ) = 0
    · simp only [K,ite_eq_left h,sub_self,norm_zero,h,zero_mul,le_refl]
    have n : ((p.1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    have eq : K p-p.2 = ((p.1:ℝ):ℂ)*(e (p.2/((p.1:ℝ):ℂ))-p.2/((p.1:ℝ):ℂ)) := by
      simp only [K,ite_eq_right h,mul_sub]
      rw [show ((p.1:ℝ):ℂ)*(p.2/((p.1:ℝ):ℂ)) = p.2 by field_simp]
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
    exact mul_le_mul_of_nonneg_left (bd _) p.1.property.1
  have cK : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h : (p.1:ℝ) = 0
    · have s : Tendsto (fun q : I × ℂ => (q.1:ℝ)*M) (𝓝 p) (𝓝 0) := by
        have ss := ((continuous_subtypeVal.comp continuous_fst).mul_const M).continuousAt (x := p)
        simpa only [Function.comp_apply,h,zero_mul] using ss.tendsto
      have sq : Tendsto (fun q : I × ℂ => ‖K q-q.2‖) (𝓝 p) (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) disp s
      have df : Tendsto (fun q : I × ℂ => K q-q.2) (𝓝 p) (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using sq))
      have sum := df.add (continuous_snd.continuousAt (x := p)).tendsto
      have kp : K p = p.2 := by simp only [K,ite_eq_left h]
      change Tendsto K (𝓝 p) (𝓝 (K p))
      rw [kp]
      simpa using sum
    · have ct : Continuous (fun q : I × ℂ => ((q.1:ℝ):ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
      have n : ((p.1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      have cm := ct.continuousAt.mul (e.continuous.continuousAt.comp
        (continuous_snd.continuousAt.div ct.continuousAt n))
      apply cm.congr
      have cr : Continuous (fun q : I × ℂ => (q.1:ℝ)) := continuous_subtypeVal.comp continuous_fst
      filter_upwards [cr.continuousAt.eventually_ne h] with q hq
      change ((q.1:ℝ):ℂ)*e (q.2/((q.1:ℝ):ℂ)) = K q
      simp only [K,ite_eq_right hq]
  have home (t : I) : IsHomeomorph (fun z => K (t,z)) := by
    by_cases h : (t:ℝ) = 0
    · have eq : (fun z => K (t,z)) = id := by funext z; simp only [K,ite_eq_left h,id_eq]
      rw [eq]
      exact (Homeomorph.refl ℂ).isHomeomorph
    · let m := Homeomorph.mulLeft₀ ((t:ℝ):ℂ) (Complex.ofReal_ne_zero.mpr h)
      have eq : (fun z => K (t,z)) = (m.symm.trans (e.trans m) : ℂ → ℂ) := by
        funext z
        change (if (t:ℝ)=0 then z else ((t:ℝ):ℂ)*e (z/((t:ℝ):ℂ))) = _
        rw [ite_eq_right h]
        simp [m,div_eq_mul_inv,mul_comm ((t:ℝ):ℂ)⁻¹]
      rw [eq]
      exact (m.symm.trans (e.trans m)).isHomeomorph
  refine ⟨⟨K,cK⟩,onzero,?_,?_,home,?_⟩
  · intro z
    simp [K]
  · intro t z hz
    change K (t,z) = z
    by_cases h : (t:ℝ) = 0
    · simp only [K,ite_eq_left h]
    have pos := lt_of_le_of_ne t.property.1 (Ne.symm h)
    have n := Complex.ofReal_ne_zero.mpr h
    have large : 1 ≤ ‖z/((t:ℝ):ℂ)‖ := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,le_div_iff₀ pos,one_mul]
      exact hz
    simp only [K,ite_eq_right h,fix _ large]
    rw [mul_comm,div_mul_cancel₀ _ n]

  · intro fixed t
    change K (t,0) = 0
    by_cases h : (t:ℝ) = 0 <;> simp [K,h,fixed]

/-- Original unmarked version of Alexander's trick. -/
theorem alexander_plane (e : ℂ ≃ₜ ℂ) (fix : ∀ z : ℂ, 1 ≤ ‖z‖ → e z = z) :
    ∃ H : ContinuousMap (I × ℂ) ℂ, (∀ z, H (0,z) = z) ∧
      (∀ z, H (1,z) = e z) ∧ (∀ (t : I) (z : ℂ), (t:ℝ) ≤ ‖z‖ → H (t,z) = z) ∧
      ∀ t : I, IsHomeomorph (fun z => H (t,z)) := by
  obtain ⟨H,start,last,off,homeo,_⟩ := alexander_plane_relative_center e fix
  exact ⟨H,start,last,off,homeo⟩

end Surface.Isotopy
end
