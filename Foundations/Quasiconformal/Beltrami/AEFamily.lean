/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AENormal
public import Foundations.Quasiconformal.Beltrami.AECompose
public import Foundations.Quasiconformal.Weyl.AEDefect
public import Foundations.Quasiconformal.Tensor.PreferredBounds

@[expose] public section
open Quasiconformal.Rings
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami
open Weyl
variable {K : ℝ}

/-- Reparametrize the whole normalized ring family inside one coefficient
ball, so the same compactness argument also works for the inverses. -/
theorem uniform_parameters (le : 1 ≤ K) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ g : Y ≃ₜ Y, Normalized g → SphereQuadratic.RingQC K g →
      ∃ μ : Disk, ‖μ.val‖ ≤ k ∧ g = (solution μ).val := by
  obtain ⟨k,kn,kl,b⟩ := Quasiconformal.Rings.uniform_dilatation le
  refine ⟨k,kn,kl,fun g ng qg => ?_⟩
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  have src (z : ℂ) : z ∈ south.target := by
    have e := south.map_source (show (↑z : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
    rwa [south_coe] at e
  have chk := qg.toFT.patch (ds.2.mono (show (univ : Set ℂ) ⊆ south.target from
    fun z _ => src z)) OnePoint.coe_injective.injOn ((0:ℂ):Y)
  rw [chart_coe] at chk
  obtain ⟨r,c,i⟩ := chk (fun z _ => finite_image ng.2.2 z)
  have ad : Admissible univ (affine g) := r.admissible isOpen_univ c i
  obtain ⟨l,ln,ll,e⟩ := Quasiconformal.Tensor.preferred_bounds (Homeomorph.refl Y)
    positiveId.oriented g qg.2.1.oriented qg.toFT
  have en := e ((0:ℂ):Y) ((0:ℂ):Y)
  simp only [chart_coe] at en
  have bd : ∀ᵐ z : ℂ, z ∈ (univ : Set ℂ) →
      ‖dbar (fderiv ℝ (affine g) z)‖ ≤ k * ‖dz (fderiv ℝ (affine g) z)‖ := by
    filter_upwards [en] with z h hz
    have a : Quasiconformal.Tensor.bound l (affine g) z := h (src z) (finite_image ng.2.2 z)
    refine b r isOpen_univ c i z hz a.1 ?_
    change 0 ≤ jac (fderiv ℝ (affine g) z)
    rw [jac_eq]
    have m := a.2.trans (mul_le_of_le_one_left (norm_nonneg _) ll.le)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) m 2)
  obtain ⟨μ,hμ,eq⟩ := (ad.sobolev isOpen_univ).coefficient isOpen_univ kn kl bd
  refine ⟨μ,hμ,unique_solution (μ := μ) ⟨⟨K,qg⟩,?_⟩ ng⟩
  filter_upwards [ad.2.1,eq] with z d a
  exact ⟨d trivial,a trivial⟩

end Surface.Beltrami
end
