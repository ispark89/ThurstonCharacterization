/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.RelativeMetricSmall
public import Foundations.Quasiconformal.Beltrami.BeltramiConnected
@[expose] public section
open Set Filter Topology Function Surface Surface.FiniteType Surface.Beltrami
open Thurston Thurston.Sphere Surface.SphereQuadratic
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

open Quasiconformal.Tensor MeasureTheory
open scoped ComplexConjugate OnePoint

/-- A normalized positively oriented quasiconformal sphere map is the chosen solution. -/
theorem normalized_representation (g : Y ≃ₜ Y) (pos : PositiveMarking g)
    (hg : Normalized g) {K : ℝ} (qc : Surface.FiniteType.RingQC K g) :
    ∃ μ : Disk, (solution μ).val = g := by
  let : IsManifold 𝓘(ℂ) ω Y := (positiveId.marked ∅).analytic
  obtain ⟨m,_,hu⟩ := fixed_tensor_sharp (Homeomorph.refl Y) positiveId.oriented g pos.oriented qc
  let μ := affineDisk m
  let v := (solution μ).val
  have hv : Quasiconformal.Tensor.Solves m v := solves_of_affine (solves μ)
  have h := transition hu hv
  have fix (z : Y) (a : v z = z) (b : g z = z) : (v.symm.trans g) z = z := by
    rw [Homeomorph.trans_apply,v.symm_apply_eq.mpr a.symm,b]
  have n := normalized μ
  have eq := fixes_three_infty h (fix _ n.2.2 hg.2.2) (OnePoint.coe_ne_infty (0:ℂ))
    (OnePoint.coe_ne_infty (1:ℂ)) (OnePoint.coe_injective.ne zero_ne_one)
    (fix _ n.1 hg.1) (fix _ n.2.1 hg.2.1)
  refine ⟨μ,?_⟩
  ext1 z
  have e : g (v.symm (v z)) = v z := eq (v z)
  rw [v.symm_apply_apply] at e
  exact e.symm

theorem inverse_representation (μ : Disk) : ∃ ν : Disk, planeSolution ν = (planeSolution μ).symm := by
  let g := (solution μ).val
  have n := normalized μ
  have hn : Normalized g.symm :=
    ⟨g.symm_apply_eq.mpr n.1.symm,g.symm_apply_eq.mpr n.2.1.symm,g.symm_apply_eq.mpr n.2.2.symm⟩
  have p := (solution μ).property
  have q := (solution_ring μ).inverse (Homeomorph.refl Y) positiveId.oriented p.oriented
  obtain ⟨ν,e⟩ := normalized_representation g.symm (Positive.of_marking p).symm.marking hn q
  refine ⟨ν,?_⟩
  ext1 z
  change affine (solution ν).val z = affine g.symm z
  rw [e]

theorem plane_pull (μ : Disk) {p : ℂ → Prop} (h : ∀ᵐ z : ℂ, p z) :
    ∀ᵐ z : ℂ, p (planeSolution μ z) := by
  obtain ⟨ν,e⟩ := inverse_representation μ
  apply plane_transfer ν
  filter_upwards [h] with z hz _
  rwa [e,Homeomorph.apply_symm_apply]

private theorem lin (L : ℂ →L[ℝ] ℂ) (d : ℂ) :
    L d = d.re * L 1 + d.im * L Complex.I := by
  have e : d = d.re • (1 : ℂ) + d.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  exact (congrArg L e).trans (by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul])

private theorem parts (A B : ℂ →L[ℝ] ℂ) :
    dz (A.comp B) = dz A * dz B + dbar A * conj (dbar B) ∧
    dbar (A.comp B) = dz A * dbar B + dbar A * conj (dz B) := by
  simp only [dz,dbar,ContinuousLinearMap.comp_apply,lin A (B 1),lin A (B Complex.I)]
  constructor <;> apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im] <;> simp <;> ring

private theorem plane_diff (μ : Disk) :
    ∀ᵐ z : ℂ, DifferentiableAt ℝ (planeSolution μ) z ∧
      dbar (fderiv ℝ (planeSolution μ) z) = μ.val z * dz (fderiv ℝ (planeSolution μ) z) :=
  (solves μ).2

theorem plane_dz_ne (μ : Disk) : ∀ᵐ z : ℂ, dz (fderiv ℝ (planeSolution μ) z) ≠ 0 := by
  obtain ⟨ν,e⟩ := inverse_representation μ
  have a := plane_pull μ (plane_diff ν)
  rw [e] at a
  filter_upwards [a,plane_diff μ] with z i h
  have comp : (planeSolution μ).symm ∘ (planeSolution μ) = id := by
    funext t; exact (planeSolution μ).symm_apply_apply t
  have t := congrArg dz (fderiv_comp z i.1 h.1)
  rw [comp,(parts _ _).1,h.2] at t
  intro bad
  rw [bad] at t
  simp [dz,Complex.I_mul_I] at t

/-- The increment in the source coefficient is controlled by the coefficient
of the second solution, up to a factor tending to one at the origin. -/
theorem solution_comp_bound (μ ν ρ : Disk)
    (eq : (solution ρ).val = (solution μ).val.trans (solution ν).val) :
    ‖ρ.val - μ.val‖ ≤ ‖ν.val‖ * (1 + ‖μ.val‖) := by
  have c : (planeSolution ν) ∘ (planeSolution μ) = planeSolution ρ := by
    funext z
    rw [planeSolution_apply,eq]
    change south ((solution ν).val (south.symm (south ((solution μ).val ↑z)))) =
      south ((solution ν).val ((solution μ).val ↑z))
    rw [south.left_inv (finite_image (normalized μ).2.2 z)]
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [plane_diff μ,plane_pull μ (plane_diff ν),plane_diff ρ,plane_dz_ne ρ,
    ae_bound μ.val,plane_pull μ (ae_bound ν.val),ae_bound ρ.val,Lp.coeFn_sub ρ.val μ.val]
    with z b a f nz hm hn hr sub
  let A := fderiv ℝ (planeSolution ν) (planeSolution μ z)
  let B := fderiv ℝ (planeSolution μ) z
  have d : fderiv ℝ (planeSolution ρ) z = A.comp B := by
    rw [← c]; exact fderiv_comp z a.1 b.1
  have db : dbar B = μ.val z * dz B := b.2
  have da : dbar A = ν.val (planeSolution μ z) * dz A := a.2
  have df := f.2
  rw [d,(parts A B).1,(parts A B).2,db,map_mul] at df
  have rel : dbar A * (1-ρ.val z*conj (μ.val z)) * conj (dz B) =
      (ρ.val z-μ.val z) * dz A * dz B := by linear_combination df
  have nzA : dz A ≠ 0 := by
    intro bad; apply nz
    rw [d,(parts A B).1,da,bad]; ring
  have nzB : dz B ≠ 0 := by
    intro bad; apply nz
    rw [d,(parts A B).1,db,bad]; simp
  rw [da] at rel
  have normeq := congrArg norm rel
  simp only [norm_mul,Complex.norm_conj] at normeq
  rw [mul_right_comm ‖ν.val _‖ ‖dz A‖] at normeq
  have l := mul_right_cancel₀ (norm_ne_zero_iff.mpr nzA)
    (mul_right_cancel₀ (norm_ne_zero_iff.mpr nzB) normeq)
  rw [sub]
  change ‖ρ.val z-μ.val z‖ ≤ _
  rw [← l]
  apply mul_le_mul hn _ (norm_nonneg _) (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_conj]
  exact add_le_add_right ((mul_le_of_le_one_left (norm_nonneg _)
    (hr.trans (mem_ball_zero_iff.mp ρ.property).le)).trans hm) _

end Teichmuller.Deformation
end
