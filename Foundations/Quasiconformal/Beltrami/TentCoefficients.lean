/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.TentTransition
public import Foundations.Quasiconformal.Beltrami.RatioGerm

@[expose] public section
/-! # An explicit local coefficient lift of finite label displacements -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami
open SphereQuadratic

/-- The center of this family represents the Beltrami equation of the original map. -/
theorem tent_coefficients_center {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : Y ≃ₜ Y) {K : ℝ} (qg : RingQC K g) (p : ι → ℂ) {R : ℝ} (hr : 0 < R)
    {t : E} {d : E → ι → ℂ} (dt : d t = 0)
    (dd : ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ d z) :
    ∃ m : E → Disk, Family t m ∧
      (∀ᵐ z : ℂ, dbar (fderiv ℝ (affine g) z) = (m t).val z * dz (fderiv ℝ (affine g) z)) ∧
      ∀ᶠ z in 𝓝 t,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((solution (m z)).val.symm.trans
        (g.trans (Tent.maps p R (d z)))) := by
  obtain ⟨k,kn,kl,b⟩ := Quasiconformal.Tensor.preferred_bounds (Homeomorph.refl Y)
    positiveId.oriented g qg.2.1.oriented qg.toFT
  have e := b ((0:ℂ):Y) ((0:ℂ):Y)
  simp only [chart_coe] at e
  have good : ∀ᵐ w : ℂ, w ∈ finitePlane g :=
    AreaFormula.ae_of_cofinite (cofinite_nonpole (R := g) fun y =>
      (finite_singleton y).preimage g.injective.injOn)
  have bound : ∀ᵐ z : ℂ, ‖dbar (fderiv ℝ (affine g) z)‖ ≤ k * ‖dz (fderiv ℝ (affine g) z)‖ := by
    filter_upwards [e,good] with w hw ok
    have mem := south.map_source (show (w : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty w)
    rw [south_coe] at mem
    exact (hw mem (by rw [south_source]; exact ok)).2
  have h := (ae_restrict_iff' (finite_open g).measurableSet).mp
    (Tent.post_deriv (finite_open g) (finite_admissible g qg) p hr)
  have ev := (h.and good).mono fun _ s => s.1 s.2
  let U := {u : ι → ℂ | Tent.size u < R ∧ R⁻¹ * Tent.size u < (1-k)/8}
  have op : IsOpen U := (isOpen_lt Tent.cont_size continuous_const).inter
    (isOpen_lt (continuous_const.mul Tent.cont_size) continuous_const)
  have h0 : (0 : ι → ℂ) ∈ U := by
    simp only [U,mem_ofPred,Tent.size,Pi.zero_apply,norm_zero,Finset.sum_const_zero,mul_zero]
    exact ⟨hr,by linarith⟩

  obtain ⟨m,hm,hs⟩ := ratio_family op h0 (affine g)
    (fun u => Tent.plane p R u ∘ affine g) kn kl bound
    (ev.mono fun _ z a => (z a).1) (by
      filter_upwards [ev] with z hz u hu
      exact ⟨R⁻¹ * Tent.size u,mul_nonneg (inv_nonneg.mpr hr.le)
        (Finset.sum_nonneg fun i _ => norm_nonneg _),hu.2,fun a => (hz a).2 u⟩)
  have lim : Tendsto d (𝓝 t) (𝓝 0) := dt ▸ dd.self_of_nhds.continuousAt.tendsto
  refine ⟨m ∘ d,?_,?_,?_⟩
  · filter_upwards [lim.eventually hm,dd] with z h1 h2
    exact h1.comp z h2
  · have e0 : Tent.plane p R 0 = id := by ext z; simp [Tent.plane]
    simpa only [Function.comp_apply,dt,e0,Function.id_comp] using hs _ h0
  filter_upwards [lim.eventually (op.eventually_mem h0)] with z hz
  exact tent_transition g qg p hr hz.1 (m (d z)) (hs _ hz)

theorem tent_coefficients {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : Y ≃ₜ Y) {K : ℝ} (qg : RingQC K g) (p : ι → ℂ) {R : ℝ} (hr : 0 < R)
    {t : E} {d : E → ι → ℂ} (dt : d t = 0)
    (dd : ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ d z) :
    ∃ m : E → Disk, Family t m ∧ ∀ᶠ z in 𝓝 t,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((solution (m z)).val.symm.trans
        (g.trans (Tent.maps p R (d z)))) := by
  obtain ⟨m,hm,_,ev⟩ := tent_coefficients_center g qg p hr dt dd
  exact ⟨m,hm,ev⟩

end Surface.Beltrami
end
