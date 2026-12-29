/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatComparison
public import Foundations.Quasiconformal.Beltrami.BeltramiNull

@[expose] public section
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g : X ≃ₜ Z}
open RiemannSurface.Flat

variable [SecondCountableTopology Z] {h : X ≃ₜ Z} {pos : 0 < K} {H : X → ℝ}
  {C : StretchAtlas (opposite q) h pos}

omit [T2Space X] in
/-- In any regular natural parameter the comparison field is the speed
of the image of its real-direction flow, in the actual target metric. -/
theorem HorizontalSpeed.at_parameter (speed : HorizontalSpeed C g H)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nat : NaturalDevelopment (opposite q) D f)
    {z : ℂ} (hz : z ∈ D) {x : X} {y : Z} (hx : f z ∈ (chartAt ℂ x).source)
    (hy : g (f z) ∈ (chartAt ℂ y).source)
    (df : DifferentiableAt ℝ (rep g x y) (chartAt ℂ x (f z))) :
    let w := chartAt ℂ y ∘ g ∘ f
    DifferentiableAt ℝ w z ∧ C.targetLength y (w z) * ‖fderiv ℝ w z 1‖ = H (f z) := by
  let a := chartAt ℂ x
  let b := chartAt ℂ y
  let e : Coordinate X := ⟨a,chart_mem_atlas _ _⟩
  let v := deriv (a ∘ f) z
  have sq : coeff q x (a (f z)) * v^2 = -1 := opposite_unit nat hz (e := e) hx
  have nz : coeff q x (a (f z)) ≠ 0 := by intro n; simp [n] at sq
  obtain ⟨x',y',hx',hy',eq⟩ := speed (f z)
  have cov : Covariant C.targetLength := fun _ _ _ ha hb => C.targetLength_change_at ha hb
  obtain ⟨d,T,nd,ds,der,sp,_⟩ := transport_frame cov hx hx' hy hy' df nz
  have dv : HasFDerivAt (a ∘ f) (scale v) z :=
    (analyticAt_chart_comp op nat.hol hz e hx).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have germ : b ∘ g ∘ f =ᶠ[𝓝 z] (rep g x y ∘ (a ∘ f)) := by
    filter_upwards [(nat.hol.continuousOn.continuousAt (op.mem_nhds hz))
      (a.open_source.mem_nhds hx)] with t ht
    exact congrArg (b ∘ g) (a.left_inv ht).symm
  have dd := (df.hasFDerivAt.comp z dv).congr_of_eventuallyEq germ
  refine ⟨dd.differentiableAt,?_⟩
  have dv2 : (v*d)^2 = 1 := by
    rw [mul_pow,ds,mul_neg,mul_comm, sq, neg_neg]
  have nv : ‖T (v*d)‖ = ‖T 1‖ := by
    rcases sq_eq_one_iff.mp dv2 with a|a <;> simp [a]
  rw [dd.fderiv,der,eq]
  change C.targetLength y (b (g (f z))) * ‖T ((1 * v) * d)‖ = _
  rw [one_mul,nv]
  exact sp

/-- The speed formula holds almost everywhere on *any* natural chart.
The image may overlap itself. Pull back null sets at regular points only. -/
theorem HorizontalSpeed.ae_parameter [CompactSpace X] (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nat : NaturalDevelopment (opposite q) D f)
    (y : Z) : let w := chartAt ℂ y ∘ g ∘ f
    ∀ᵐ z : ℂ, z ∈ D → g (f z) ∈ (chartAt ℂ y).source →
      DifferentiableAt ℝ w z ∧ C.targetLength y (w z) * ‖fderiv ℝ w z 1‖ = H (f z) := by
  let U (x : X) := (chartAt ℂ x).source
  obtain ⟨s,cov⟩ := isCompact_univ.elim_finite_subcover U (fun x => (chartAt ℂ x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
  have all (i : ↥s) :
      ∀ᵐ z : ℂ, z ∈ D → f z ∈ U i → g (f z) ∈ (chartAt ℂ y).source →
        DifferentiableAt ℝ (rep g i y) (chartAt ℂ i.val (f z)) := by
    let a := chartAt ℂ i.val
    let e : Coordinate X := ⟨a,chart_mem_atlas _ _⟩
    have ae := preferred_sharp b bs g orient qc i.val y
    filter_upwards [ae_preimage_on_regular (a ∘ f) (ae_iff.mp ae)] with z good hz hx hy
    have an := analyticAt_chart_comp op nat.hol hz e hx
    have dn : deriv (a ∘ f) z ≠ 0 := by
      intro h
      have hq := opposite_unit nat hz (e := e) hx
      change _ * deriv (a ∘ f) z ^ 2 = (-1:ℂ) at hq
      simp [h] at hq
    have ok := not_not.mp (good ⟨_,an.hasStrictDerivAt,dn⟩)
    exact (ok (a.map_source hx) (by change g (a.symm (a (f z))) ∈ _; rwa [a.left_inv hx])).1
  filter_upwards [ae_all_iff.mpr all] with z hz hd hy
  obtain ⟨x,hx,src⟩ := mem_iUnion₂.mp (cov (mem_univ (f z)))
  exact speed.at_parameter op nat hd src hy (hz ⟨x,hx⟩ hd src hy)

end Teichmuller.Hubbard
