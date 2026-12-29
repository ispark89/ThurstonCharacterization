/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SphereMRMT
public import Foundations.RiemannSurfaces.Cylinders.StripDeck

@[expose] public section
open Set Surface Surface.FiniteType Thurston Thurston.Sphere
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Quasiconformal.AhlforsBers

/-- A globally periodic measurable affine representative for the spherical
cylinder parameter. It is univalent locally at every point away from a pole. -/
theorem finite_parameter {H : ℝ} {u : ℂ → Y}
    (du : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip H))
    (emb : ∀ z ∈ strip H, ∀ w ∈ strip H, u z = u w ↔ ∃ n : ℤ, z = w + n) :
    ∃ p : ℂ → ℂ, Measurable p ∧ (∀ z, p (z+1) = p z) ∧
      ∀ x ∈ strip H, u x ≠ ∞ → ∃ D, IsOpen D ∧ x ∈ D ∧ D ⊆ strip H ∧
        DifferentiableOn ℂ p D ∧ InjOn p D ∧ ∀ z ∈ D, u z = (p z : Y) := by
  classical
  let V := strip H ∩ u ⁻¹' south.source
  have op : IsOpen (strip H) := isOpen_lt Complex.continuous_im.abs continuous_const
  have ov : IsOpen V := du.continuousOn.isOpen_inter_preimage op south.open_source
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  have dv : DifferentiableOn ℂ (south ∘ u) V :=
    mdifferentiableOn_iff_differentiableOn.mp
      (ds.1.comp (du.mono inter_subset_left) (fun _ h => h.2))
  let p := V.piecewise (south ∘ u) (fun _ => (0:ℂ))
  have ep {z : ℂ} (hz : z ∈ V) : p z = (south ∘ u) z := piecewise_eq_of_mem _ _ _ hz
  refine ⟨p,dv.continuousOn.measurable_piecewise continuousOn_const ov.measurableSet,?_,?_⟩
  · intro z
    have sh : z+1 ∈ strip H ↔ z ∈ strip H := by simp [strip]
    by_cases hz : z ∈ strip H
    · have e := (emb _ (sh.mpr hz) z hz).mpr ⟨1,by simp⟩
      simp only [p,V,piecewise,mem_inter_iff,mem_preimage,Function.comp_apply,sh,e]
    · simp [p,V,sh,hz]
  intro x hx fin
  obtain ⟨W,ow,xw,sub,inj⟩ := Quasiconformal.Tensor.deck_local emb hx
  have xv : x ∈ V := ⟨hx, show u x ∈ south.source by rw [south_source]; exact fin⟩
  refine ⟨W ∩ V,ow.inter ov,⟨xw,xv⟩,inter_subset_left.trans sub,
    (dv.mono inter_subset_right).congr (fun _ h => ep h.2),?_,?_⟩
  · intro z hz w hw e
    rw [ep hz.2,ep hw.2] at e
    exact inj hz.1 hw.1 (south.injOn hz.2.2 hw.2.2 e)
  · intro z hz
    rw [ep hz.2]
    exact (south.left_inv hz.2.2).symm

end Quasiconformal.AhlforsBers
end
