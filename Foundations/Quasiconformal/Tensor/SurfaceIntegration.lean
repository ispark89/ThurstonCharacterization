/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.DeformedParameter
public import Foundations.Quasiconformal.Beltrami.BeltramiPaste
public import Foundations.Quasiconformal.Rings.PlaneCylinder

@[expose] public section
open Quasiconformal.Rings Surface Surface.FiniteType
/-! # The measurable Riemann mapping theorem on marked surfaces

Suppose annular distortion were unbounded. Model a bad sequence of annuli
in disjoint unit balls. Their local coefficients have the same bound
strictly below one, so a single coefficient on the plane realizes them
all. One normalized solution has some finite K. The comparison with the
deformed charts is conformal on each annulus, contradicting the sequence.
This does not require the sharp dilatation formula for the planar solution.
-/

open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

omit [IsManifold 𝓘(ℂ) ω X] in
private theorem realize_patch (A : Cylinder (∅ : Set X)) (w : ℂ) :
    ∃ (B : Cylinder (∅ : Set ℂ)) (p : Param X), p.U = B.region ∧ p.U ⊆ Metric.ball w 1 ∧
      B.modulus = A.modulus ∧ InjOn p.f p.U ∧ p.f '' p.U = A.region := by
  obtain ⟨B,f,op,inc,m,hol,inj,im⟩ := plane_model A w
  have fin (x : X) : (B.region ∩ f ⁻¹' {x}).Finite := by
    apply Set.Subsingleton.finite
    rintro z ⟨zd,ez⟩ y ⟨yd,ey⟩
    exact inj zd yd ((show f z = x from ez).trans (show f y = x from ey).symm)
  exact ⟨B,⟨B.region,op,f,hol,fin⟩,rfl,inc,m,inj,im⟩

/-- Simultaneous control on a countable list, regardless of intersections
and repetitions of the original cylinders. Only the plane models are disjoint. -/
theorem countable_distortion (μ : Ball X) (A : ℕ → Cylinder (∅ : Set X)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i, ∃ B : @Cylinder X _ (deformedAtlas μ) ∅,
      (@Cylinder.region X _ (deformedAtlas μ) ∅ B) = (A i).region ∧ (A i).modulus / K ≤ (@Cylinder.modulus X _ (deformedAtlas μ) ∅ B) ∧
        (@Cylinder.modulus X _ (deformedAtlas μ) ∅ B) ≤ K * (A i).modulus := by
  obtain ⟨w,sep⟩ := disjoint_centers
  choose B p dom inc m inj im using fun i => realize_patch (A i) (w i)
  have dis : Pairwise (fun i j => Disjoint (p i).U (p j).U) :=
    fun i j ne => (sep ne).mono (inc i) (inc j)
  obtain ⟨ν,eq⟩ := paste_disks (fun i => (p i).U) (fun i => (p i).op) dis
    (fun i => μ.val (p i)) μ.property.2 (fun i => μ.val.norm_coe_le_norm _)
  obtain ⟨K,q,_,_⟩ := plane_patch ν (D := univ) differentiableOn_id (injOn_id _)
  refine ⟨K,q.1,fun i => ?_⟩
  obtain ⟨C,ec,lo,hi⟩ := q.2 (B i) (subset_univ _)
  have ce : C.region = planeSolution ν '' (p i).U := by rw [dom]; exact ec
  have hol := deformed_parameter μ (p i) (inj i) ν (eq i)
  have ji : InjOn ((p i).f ∘ (planeSolution ν).symm) (planeSolution ν '' (p i).U) :=
    (inj i).comp (planeSolution ν).symm.injective.injOn (by
      rintro _ ⟨z,hz,rfl⟩
      rwa [Homeomorph.symm_apply_apply])
  obtain ⟨E,re,me⟩ := @patch_cylinder ℂ X _ _ _ (deformedAtlas μ) _ _ hol ji C ce.subset
  refine ⟨E,?_,?_,?_⟩
  · rw [re,ce,image_image]
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using im i
  · rwa [me,← m i]
  · rwa [me,← m i]

/-- A finite distortion bound for the change of complex structure. -/
theorem deformed_ringQC (μ : Ball X) : DeformedRingQC μ := by
  by_contra h
  have bad (i : ℕ) : ∃ A : Cylinder (∅ : Set X),
      ¬ ∃ B : @Cylinder X _ (deformedAtlas μ) ∅, (@Cylinder.region X _ (deformedAtlas μ) ∅ B) = A.region ∧
        A.modulus / ((i:ℝ) + 1) ≤ (@Cylinder.modulus X _ (deformedAtlas μ) ∅ B) ∧ (@Cylinder.modulus X _ (deformedAtlas μ) ∅ B) ≤ ((i:ℝ) + 1) * A.modulus := by
    by_contra hn
    apply h
    refine ⟨(i:ℝ) + 1, by simp, fun A => ?_⟩
    rw [show Homeomorph.refl X '' A.region = A.region from Set.image_id _]
    exact not_not.mp (fun nex => hn ⟨A,nex⟩)
  choose A fail using bad
  obtain ⟨K,hK,ok⟩ := countable_distortion μ A
  obtain ⟨i,hi⟩ := exists_nat_gt K
  have le : K ≤ (i:ℝ) + 1 := by linarith
  obtain ⟨B,e,lo,up⟩ := ok i
  have pos : 0 ≤ (A i).modulus := (div_pos (A i).hpos (A i).cpos).le
  exact fail i ⟨B,e,(div_le_div_of_nonneg_left pos (zero_lt_one.trans_le hK) le).trans lo,
    up.trans (mul_le_mul_of_nonneg_right le pos)⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]

/-- A canonical choice of variable targets for the given charted base. -/
def integration (A : Base S) : Integration A :=
  integration_of_ringQC A (@deformed_ringQC A.X A.topology A.charted A.analytic)

theorem integration_exists (A : Base S) : Nonempty (Integration A) :=
  ⟨integration A⟩

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

/-- Surface MRMT. The change of marking is a QC solution and any two
solutions differ by a biholomorphic change of target. -/
theorem _root_.Quasiconformal.surface_measurable_riemann_mapping (A : Base S) (μ : Ball A.X) :
    ∃ M : Base S, Solves μ (A.f.symm.trans M.f) ∧
      ∀ N : Base S, Solves μ (A.f.symm.trans N.f) →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((A.f.symm.trans M.f).symm.trans (A.f.symm.trans N.f)) ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((A.f.symm.trans N.f).symm.trans (A.f.symm.trans M.f)) := by
  let I := integration A
  exact ⟨I.deform μ, I.solves μ, fun _ h => ⟨transition h (I.solves μ), transition (I.solves μ) h⟩⟩

end Quasiconformal.Tensor
end
