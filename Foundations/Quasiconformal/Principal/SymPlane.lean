/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SphereMRMT

@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

/-- Precomposing by a rigid Euclidean change of parameter preserves the
directional difference estimates. -/
private theorem pre_rigid {f : ℂ ≃ₜ ℂ} (ad : Admissible univ f)
    (g : ℂ ≃ₜ ℂ) (m : MeasurePreserving g volume volume) (d : Differentiable ℝ g)
    (tr : ∀ a : ℂ, ‖a‖ = 1 → ∃ b : ℂ, ‖b‖ = 1 ∧
      ∀ (z : ℂ) (t : ℝ), g (z + t • a) = g z + t • b) :
    Admissible univ (g.trans f) := by
  refine ⟨(g.trans f).continuous.continuousOn,?_,?_⟩
  · filter_upwards [m.quasiMeasurePreserving.ae ad.2.1] with z h _
    exact (h trivial).comp z (d z)
  intro s cp _ a ha
  obtain ⟨b,hb,e⟩ := tr a ha
  obtain ⟨C,bound⟩ := ad.2.2 _ (cp.image g.continuous) (subset_univ _) b hb
  refine ⟨C,?_⟩
  filter_upwards [bound] with n h
  rw [m.setIntegral_image_emb g.measurableEmbedding (fun w => ‖diff f b n w‖ ^ 2)] at h
  simpa only [diff, Homeomorph.trans_apply,e] using h

/-- Two plane homeomorphisms solving the same equation differ by a complex
affine postcomposition. No normalization of the second map is needed. -/
theorem NormalPlane.affine {ν : Coeff} {f g : ℂ ≃ₜ ℂ} (small : ‖ν‖ < 1)
    (a : NormalPlane ν f) (ad : Admissible univ g) (eq : PlaneEquation ν g) :
    ∃ A B : ℂ, ∀ z, g z = A * f z + B := by
  let w := f.symm.trans g
  have fac := Surface.Weyl.factor isOpen_univ ad a.2.2.1 f.injective.injOn
    (fun o _ => f.isOpenMap _ o) (w := w)
    (fun z _ => by simp [w]) (μ := ⇑ν) (by
      filter_upwards [ae_bound ν,eq,a.2.2.2] with z l e h _
      exact ⟨l.trans_lt small,e.2,h.2⟩)
  have d : Differentiable ℂ w := by
    intro z
    obtain ⟨x,rfl⟩ := f.surjective z
    exact fac x trivial
  have p : Tendsto w (cobounded ℂ) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]; exact w.toCocompactMap.cocompact_tendsto'
  obtain ⟨A,B,_,e⟩ := entire_affine_of_proper_injOutside d p isCompact_empty w.injective.injOn
  exact ⟨A,B,fun z => by simpa [w] using e (f z)⟩

/-- The affine conjugate of unit translation cannot have a fixed point. -/
theorem plane_step {ν : Coeff} {f : ℂ ≃ₜ ℂ} (small : ‖ν‖ < 1)
    (a : NormalPlane ν f) (per : ∀ᵐ z : ℂ, ν (z+1) = ν z) :
    ∀ z, f (z+1) = f z + 1 := by
  let g := Homeomorph.addRight (1 : ℂ)
  have m : MeasurePreserving g volume volume := measurePreserving_add_right volume 1
  have d (z : ℂ) : HasFDerivAt g (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add_const 1
  have ad := pre_rigid a.2.2.1 g m (fun z => (d z).differentiableAt)
    (fun v hv => ⟨v,hv,fun z t => add_right_comm z (t • v) 1⟩)
  have eq : PlaneEquation ν (g.trans f) := by
    filter_upwards [m.quasiMeasurePreserving.ae a.2.2.2,per] with z h e
    have u : HasFDerivAt (g.trans f) (fderiv ℝ f (g z)) z := h.1.hasFDerivAt.comp z (d z)
    change ν (g z) = ν z at e
    exact ⟨u.differentiableAt,by rw [u.fderiv,h.2,e]⟩
  obtain ⟨A,B,e⟩ := a.affine small ad eq
  change ∀ z, f (z+1) = A * f z + B at e
  have b : B = 1 := by simpa [a.1,a.2.1] using (e 0).symm
  have i : A = 1 := by
    by_contra h
    have n : 1 - A ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    obtain ⟨z,hz⟩ := f.surjective (B / (1 - A))
    have same : f (z+1) = f z := by
      rw [e,hz]
      field_simp
      ring
    exact one_ne_zero (add_left_cancel ((f.injective same).trans (add_zero z).symm))
  simpa only [b,i,one_mul] using e

private theorem reflected_wirtinger (L : ℂ →L[ℝ] ℂ) :
    let C : ℂ →L[ℝ] ℂ := conjCLE
    dbar (C.comp (L.comp C)) = conj (dbar L) ∧
      dz (C.comp (L.comp C)) = conj (dz L) := by
  simp only [dbar,dz,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply,map_one,Complex.conj_I,map_neg,map_div₀,map_add,map_sub,map_mul,
    map_ofNat]
  constructor <;> ring

/-- After unit translation has been fixed, conjugating either line reflection
gives a reflection with the same linear part. -/
theorem plane_reflect {ν : Coeff} {f : ℂ ≃ₜ ℂ} (small : ‖ν‖ < 1)
    (a : NormalPlane ν f) (step : ∀ z, f (z+1) = f z + 1) (H : ℝ)
    (ref : ∀ᵐ z : ℂ, ν (conj z + H * Complex.I) = conj (ν z)) :
    ∃ c : ℂ, ∀ z, f (conj z + H * Complex.I) = conj (f z) + c := by
  let C := conjCLE.toHomeomorph
  let g := C.trans (Homeomorph.addRight (H * Complex.I))
  have m : MeasurePreserving g volume volume :=
    (measurePreserving_add_right volume _).comp Complex.conjLIE.measurePreserving
  have d (z : ℂ) : HasFDerivAt g (conjCLE : ℂ →L[ℝ] ℂ) z :=
    conjCLE.hasFDerivAt.add_const _
  have ad := pre_rigid a.2.2.1 g m (fun z => (d z).differentiableAt) (by
    intro v hv
    refine ⟨conj v,(norm_conj v).trans hv,?_⟩
    intro z t
    change conj (z + t • v) + H * Complex.I = conj z + H * Complex.I + t • conj v
    simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal]
    exact add_right_comm _ _ _)
  let h := (g.trans f).trans C
  have ac : Admissible univ h := ad.comp isOpen_univ (φ := conjCLE) conjCLE.contDiff
  have eq : PlaneEquation ν h := by
    filter_upwards [m.quasiMeasurePreserving.ae a.2.2.2,ref] with z u e
    let c : ℂ →L[ℝ] ℂ := conjCLE
    have v : HasFDerivAt h (c.comp ((fderiv ℝ f (g z)).comp c)) z :=
      conjCLE.hasFDerivAt.comp z (u.1.hasFDerivAt.comp z (d z))
    change ν (g z) = conj (ν z) at e
    refine ⟨v.differentiableAt,?_⟩
    rw [v.fderiv,(reflected_wirtinger _).1,(reflected_wirtinger _).2,
      u.2,e,map_mul,starRingEnd_self_apply]
  obtain ⟨A,B,e⟩ := a.affine small ac eq
  change ∀ z, conj (f (conj z + H * Complex.I)) = A * f z + B at e
  have i : A = 1 := by
    have u := e 1
    have v := e 0
    simp only [map_zero,zero_add,a.1,mul_zero] at v
    simp only [map_one,add_comm (1 : ℂ) (↑H * Complex.I),step,map_add,v,a.2.1,mul_one] at u
    exact add_right_cancel (u.symm.trans (add_comm _ _))
  refine ⟨conj B,fun z => ?_⟩
  simpa only [i,one_mul,map_add,starRingEnd_self_apply] using congrArg conj (e z)

end Quasiconformal.AhlforsBers
end
