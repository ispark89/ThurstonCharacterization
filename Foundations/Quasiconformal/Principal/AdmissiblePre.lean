/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SphereMRMT

@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate Manifold
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami Quasiconformal.Rings Surface.FiniteType

/-- Estimate the oscillation in a holomorphic parameter by taking the
round ring in the parameter domain and transferring its cylinder before
applying the analytic area bound to a smooth approximation. -/
theorem SmoothLimit.admissible_pre {D : Set ℂ} {g : ℂ → ℂ} {f : ℂ ≃ₜ ℂ}
    (a : SmoothLimit f) (op : IsOpen D) (dg : DifferentiableOn ℂ g D) (ig : InjOn g D) :
    Admissible D (f ∘ g) := by
  have patch := fun A => patch_cylinder (mdifferentiableOn_iff_differentiableOn.mpr dg) ig A
  have q : RingOn 1 D g := by
    refine ⟨le_rfl,fun A inc => ?_⟩
    obtain ⟨B,im,e⟩ := patch A inc
    exact ⟨B,im,by simp [e],by simp [e]⟩
  obtain ⟨K,k,F,t,b⟩ := a
  let m := Real.log 2 / (2*Real.pi)
  have mp : 0 < m := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have c := f.continuous.comp_continuousOn dg.continuousOn
  have l (S : Set ℂ) (cp : IsCompact S) (sd : S ⊆ D) :
      TendstoUniformlyOn (fun n => F n ∘ g) (f ∘ g) atTop S := by
    have u := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t
      (g '' S) (cp.image_of_continuousOn (dg.continuousOn.mono sd))
    exact (u.comp g).mono (mapsTo_image g S)
  refine admissible_of_osc op c (f.injective.comp_injOn ig)
    ⟨16*K/m,by positivity,oscillation_of_locallyUniformLimit c
      (fun {_} ou i => by rw [image_comp]; exact f.isOpenMap _ (q.open_image op ou i))
      l (by positivity) ?_⟩
  intro x y r rp sub hy
  obtain ⟨A,reg,ma⟩ := round_ring x rp
  have sb : A.region ⊆ ball x (4*r) := by rw [reg]; exact fun _ h => h.2
  obtain ⟨P,ip,ep⟩ := patch A (sb.trans (ball_subset_closedBall.trans sub))
  obtain ⟨B,hc,bh,im⟩ := ImageEnergy.normalize P
  filter_upwards with n
  have span := q.loop_span_post (F n) op dg.continuousOn ig
    (x := x) (l := 2*r) (R := 4*r) (by linarith) sub (hy.trans (by linarith))
    B (by rw [im,ip,reg])
  have area := ImageEnergy.area_bound B hc (F n)
    (contDiff_iff_contDiffAt.mpr (fun z => (b n z).1)) k (fun z => (b n z).2) dist_nonneg span
  have inc : F n '' B.region ⊆ (F n ∘ g) '' ball x (4*r) := by
    rw [im,ip,image_comp]; exact image_mono (image_mono sb)
  have fin : volume ((F n ∘ g) '' ball x (4*r)) ≠ ⊤ :=
    (measure_lt_top_mono (image_mono ball_subset_closedBall)
      ((isCompact_closedBall x (4*r)).image_of_continuousOn
        ((F n).continuous.comp_continuousOn (dg.continuousOn.mono sub))).measure_lt_top).ne
  have le := area.trans (mul_le_mul_right (measure_mono inc) _)
  rw [bh,ep,ma] at le
  have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin)).mp le
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal k.le] at h
  change (dist ((F n ∘ g) y) ((F n ∘ g) x)/4)^2 * m ≤
    K * volume.real ((F n ∘ g) '' ball x (4*r)) at h
  rw [div_mul_eq_mul_div,le_div_iff₀ mp]
  linarith

/-- Admissibility of a normalized solution in an arbitrary univalent
parameter, independent of geometric MRMT. -/
theorem admissible_pre {D : Set ℂ} {g : ℂ → ℂ} {ν : Coeff} {f : ℂ ≃ₜ ℂ}
    (op : IsOpen D) (small : ‖ν‖ < 1) (a : NormalPlane ν f)
    (dg : DifferentiableOn ℂ g D) (ig : InjOn g D) :
    Admissible D (f ∘ g) := by
  have s : Supported 1 (diskCoeff 1 ν) := by
    filter_upwards [diskForcing_ae ⊤ 1 ν] with z e hz
    exact e.trans (indicator_of_notMem hz _)
  obtain ⟨u,eu,_,fu,_⟩ := compact_pair zero_lt_one s ((diskCoeff_norm 1 ν).trans_lt small)
  let v := centered u
  have vz : v 0 = 0 := centered_zero _
  obtain ⟨μ,R,rp,sμ,b,res⟩ := exterior_coefficient ν v vz
  obtain ⟨w,ew,aw,_,iw⟩ := compact_pair rp sμ (b.trans_lt small)
  let h := v.trans (inverted w)
  have hz : h 0 = 0 := by change inverted w (v 0) = 0; rw [vz,inverted_zero]
  have n : h 1 ≠ 0 := fun e => one_ne_zero (h.injective (e.trans hz.symm))
  let F := h.trans (Homeomorph.mulRight₀ (h 1)⁻¹ (inv_ne_zero n))
  have eq : PlaneEquation ν h :=
    glue_equation ν μ v w vz fu.admissible aw (centered_equation eu) ew res
  have p : NormalPlane ν F := by
    refine ⟨?_,mul_inv_cancel₀ n,(fu.trans iw).admissible.comp isOpen_univ
      (φ := fun z => z * (h 1)⁻¹) (contDiff_id.mul contDiff_const),?_⟩
    · change h 0 * (h 1)⁻¹ = 0
      rw [hz,zero_mul]
    filter_upwards [eq] with z r
    exact equation_post (f := h) (g := fun w => w * (h 1)⁻¹) r
      (differentiableAt_id.mul_const _)
  rw [a.unique small p]
  exact ((fu.trans iw).admissible_pre op dg ig).comp op
    (φ := fun z => z * (h 1)⁻¹) (contDiff_id.mul contDiff_const)

end Quasiconformal.AhlforsBers
end
