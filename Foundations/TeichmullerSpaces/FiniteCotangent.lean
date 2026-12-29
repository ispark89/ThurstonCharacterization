/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteStrebel
public import Foundations.TeichmullerSpaces.InfinitesimalInput
public import Foundations.TeichmullerSpaces.SmoothDeformation

@[expose] public section
/-! # Cotangent estimates for the marked projection -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology MeasureTheory
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace Surface
open SphereQuadratic

namespace FiniteType
variable {S T : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
  [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] [ConnectedSpace T]
  [CompactSpace T] [ChartedSpace Plane T] [OrientedSurface T]
  {P : Set S} {D : Set T}

open _root_.Surface.Beltrami

/-- A commutative square after changing both coordinates by solutions.
No assumption about the variation of solutions with the coefficient. -/
theorem square_of_solutions {F : ThurstonMap S} {A B : Frame S} {R : Y → Y}
    (sq : Square F A B R) {μ : Coeff} {u v : SphereMarking Y}
    (small : ‖μ‖ < 1) (hu : Solves μ u.val)
    (hv : Solves (Surface.Beltrami.pull sq.1 sq.degree.finite μ) v.val) :
    F.sigma (point F (postmark A u)) = point F (postmark B v) := by
  let ν := pullDisk sq.1 sq.degree.finite ⟨μ,mem_ball_zero_iff.mpr small⟩
  let T := u.val ∘ R ∘ v.val.symm
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T :=
    sphere_weyl (μ := ν) hu.1 sq.1 sq.degree.finite
      (equation_comp sq.1 sq.degree.finite (nonsingular sq.1 sq.degree.finite)
        hu.2 (pull_ae sq.1 sq.degree.finite μ)) hv
  have fin : (T ⁻¹' {OnePoint.infty}).Finite := by
    apply ((sq.degree.finite (u.val.symm OnePoint.infty)).preimage
      v.val.symm.injective.injOn).subset
    intro z hz
    exact u.val.eq_symm_apply.mpr hz
  have square : Square F (postmark A u) (postmark B v) T := by
    refine ⟨rationalOnSphere_of_mdifferentiable hol fin, ?_⟩
    intro x
    change u.val (R (v.val.symm (v.val (B.a x)))) = u.val (A.a (F.f x))
    rw [Homeomorph.symm_apply_apply,sq.2]
  exact square.sigma

/-- DH §3 on smooth deformations. Restrict the target variations to test
fields supported off finitely many exceptional values. The dual trace
identity bounds the derivative and hence the local Lipschitz constant. -/
theorem square_rate (F : ThurstonMap S) (A B : Frame S) (R : Y → Y)
    (sq : Square F A B R) {k : ℝ} (hk : 0 ≤ k)
    (bd : ∀ (q : Q (B.a '' F.P)) (r : Q (A.a '' F.P)), Push R q r → dhNorm r ≤ k * dhNorm q)
    (l : ℝ) (hl : k < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y,
      extremalDistance x (point F A) < δ → extremalDistance y (point F A) < δ →
      extremalDistance (F.sigma x) (F.sigma y) ≤ l * extremalDistance x y := by
  let := metric F.pcf (Or.inl F.sphere)
  let L := Surface.Beltrami.pull sq.1 sq.degree.finite
  obtain ⟨E,fe,reg⟩ := smooth_pull sq.1 sq.degree.finite
  let D : smoothFields E →L[ℂ] smoothFields ∅ :=
    (L.comp (smoothFields E).subtypeL).codRestrict (smoothFields ∅)
      (fun v => smoothFields_iff.mpr (reg v.val (smoothFields_iff.mp v.property)))
  obtain ⟨u,u0,hu⟩ := smooth_family E
  obtain ⟨v,v0,hv⟩ := smooth_family ∅
  obtain ⟨cp,hp⟩ := External.smooth_infinitesimal_duality F.pcf A fe u u0 hu
  obtain ⟨cs,hs⟩ := External.smooth_infinitesimal_duality F.pcf B finite_empty v v0 hv
  have lift : F.sigma ∘ smoothPoint F.P A u =ᶠ[𝓝 0] smoothPoint F.P B v ∘ D := by
    have td : Tendsto D (𝓝 0) (𝓝 0) := D.map_zero ▸ D.continuous.continuousAt.tendsto (x := 0)
    filter_upwards [hu,td.eventually hv,Metric.isOpen_ball.eventually_mem
      (Metric.mem_ball_self (x := (0 : smoothFields E)) one_pos)] with μ a b h
    exact square_of_solutions sq (μ := μ.val) (u := u μ) (v := v (D μ))
      (mem_ball_zero_iff.mp h) a.1 b.1
  have dual (q : Q (B.a '' F.P)) : ∃ r : Q (A.a '' F.P),
      dhNorm r ≤ k * dhNorm q ∧ ∀ μ : smoothFields E,
        2 * test q (D μ).val 1 = 2 * test r μ.val 1 := by
    obtain ⟨r,⟨push,pair⟩,_⟩ := proposition_3_2 F A B R sq q
    exact ⟨r,bd q r push,fun μ => congrArg (fun a : ℝ => 2 * a) (pair μ.val 1)⟩
  have rate := hp.rate hs cp cs F.sigma D lift hk dual l hl
  obtain ⟨δ,hδ,bd'⟩ := rate
  refine ⟨δ,hδ,fun x y hx hy => ?_⟩
  have r := bd' x y
  erw [smooth_origin _ A u u0,teichMetric_dist F,teichMetric_dist F,
    teichMetric_dist F,teichMetric_dist F] at r
  exact r hx hy

end FiniteType
end Surface
end
