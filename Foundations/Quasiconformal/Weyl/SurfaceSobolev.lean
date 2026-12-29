/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SobolevQC
public import Foundations.Quasiconformal.Weyl.ChartRatio
public import Foundations.Quasiconformal.Weyl.WeakPasting
public import Foundations.Quasiconformal.Weyl.SurfaceSign
public import Foundations.Quasiconformal.Weyl.SurfaceDistortion

@[expose] public section
open Quasiconformal.Rings
/-! # A chartwise Sobolev definition on Riemann surfaces

A common k works for all univalent source parameters and all target
charts. On each connected parameter domain the same choice of orientation
is used throughout. The definition only tests weak derivatives. -/
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff
noncomputable section
namespace Surface.Weyl
open Beltrami

variable {X Z : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

def SurfaceSobolevQC (u : X ≃ₜ Z) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ (D : Set ℂ), IsOpen D → IsPreconnected D →
    ∀ (p : ℂ → X), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D → InjOn p D →
      ∃ b : Bool, ∀ y : Z, WeakBound k (D ∩ (u ∘ p) ⁻¹' (chartAt ℂ y).source)
        (chartValue (u ∘ p) b y)

theorem surface_sobolev_of_ring {u : X ≃ₜ Z} {K : ℝ} (q : Surface.FiniteType.RingQC K u) :
    SurfaceSobolevQC u := by
  obtain ⟨k,hk,lt,bd⟩ := Quasiconformal.Rings.uniform_dilatation q.1
  refine ⟨k,hk,lt,?_⟩
  intro D op conn p dp ip
  let f := u ∘ p
  have c : ContinuousOn f D := u.continuous.comp_continuousOn dp.continuousOn
  have j : InjOn f D := u.injective.comp_injOn ip
  let V (y : Z) := D ∩ f ⁻¹' (chartAt ℂ y).source
  have o (y : Z) : IsOpen (V y) := c.isOpen_inter_preimage op (chartAt ℂ y).open_source
  have r (y : Z) := q.patch (dp.mono (show V y ⊆ D from inter_subset_left))
    (ip.mono inter_subset_left) y (fun _ h => h.2)
  have s := surface_sign op conn c j (by
    intro y U ou sub range
    exact (r y).1.open_image (o y) ou (fun _ h => ⟨sub h,range h⟩))
  have reduce {g : ℂ → ℂ} {y : Z} (rg : Quasiconformal.Rings.RingOn K (V y) g)
      (cg : ContinuousOn g (V y)) (ig : InjOn g (V y))
      (pos : ∀ᵐ z, z ∈ V y → 0 ≤ jac (fderiv ℝ g z)) : WeakBound k (V y) g := by
    have a := rg.admissible (o y) cg ig
    refine ⟨_,_,a.sobolev (o y),?_⟩
    filter_upwards [pos,a.2.1] with z h d hz
    exact bd rg (o y) cg ig z hz (d hz) (h hz)
  rcases s with h|h
  · refine ⟨false,fun y => reduce (y := y) (r y).1 (r y).2.1 (r y).2.2 ?_⟩
    exact Eventually.of_forall fun z hz => h y z hz.1 hz.2
  refine ⟨true,fun y => ?_⟩
  obtain ⟨ry,cy,iy⟩ := r y
  apply reduce (y := y) ry.conj cy.star (fun _ hx _ hy e => iy hx hy (by simpa using congrArg star e))
  filter_upwards [(ry.admissible (o y) cy iy).2.1] with z d hz
  have a := h y z hz.1 hz.2
  change 0 ≤ jac (fderiv ℝ (Complex.conjCLE ∘ (chartAt ℂ y ∘ f)) z)
  rw [(Complex.conjCLE.hasFDerivAt.comp z (d hz).hasFDerivAt).fderiv]
  simp [jac,Complex.mul_im,f] at a ⊢
  linarith


private theorem classical_ratio {k : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D)
    (hk : 0 ≤ k) (lt : k < 1) (h : WeakBound k D f) :
    ∃ μ : Coeff, ‖μ‖ ≤ k ∧ Admissible D f ∧ ∀ᵐ z, z ∈ D →
      μ z = dbar (fderiv ℝ f z) / dz (fderiv ℝ f z) ∧
      dbar (fderiv ℝ f z) = μ z * dz (fderiv ℝ f z) := by
  obtain ⟨⟨K,q⟩,bd⟩ := h.classical op cf inj hk lt
  have a := q.admissible op cf inj
  obtain ⟨μ,le,r⟩ := (a.sobolev op).ratio op hk lt (bd.mono fun _ b hz => (b hz).2)
  refine ⟨μ.val,le,a,?_⟩
  filter_upwards [bd,r] with z l e hz
  have ez : μ.val z = dbar (fderiv ℝ f z) / dz (fderiv ℝ f z) := e hz
  refine ⟨ez,?_⟩
  by_cases d : dz (fderiv ℝ f z) = 0
  · have b := (l hz).2
    rw [d,norm_zero,mul_zero] at b
    rw [d,mul_zero]
    exact norm_le_zero_iff.mp b
  rw [ez,div_mul_cancel₀ _ d]

private theorem straighten {D : Set ℂ} {f : ℂ → ℂ} (op : IsOpen D)
    (hf : Admissible D f) (ν : Disk)
    (eq : ∀ᵐ z, z ∈ D → dbar (fderiv ℝ f z) = ν.val z * dz (fderiv ℝ f z)) :
    ∀ z ∈ D, DifferentiableAt ℂ (f ∘ (planeSolution ν).symm) (planeSolution ν z) := by
  let g := planeSolution ν
  obtain ⟨K,q,cg,ig⟩ := plane_patch ν (D := D) differentiableOn_id (injOn_id _)
  change Quasiconformal.Rings.RingOn K D g at q
  apply factor op hf (q.admissible op cg ig) g.injective.injOn (fun ou _ => g.isOpenMap _ ou)
    (w := f ∘ g.symm) (by intro z _; simp) (μ := ν.val)
  filter_upwards [eq,ae_bound ν.val,(solves ν).2] with z a b c hz
  exact ⟨b.trans_lt (mem_ball_zero_iff.mp ν.property),a hz,c.2⟩

omit [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
private theorem hol_chart {p : ℂ → Z} {x : ℂ} (y : Z) (b : Bool) (g : ℂ ≃ₜ ℂ)
    (d : DifferentiableAt ℂ (chartValue p b y ∘ g.symm) (g x)) :
    DifferentiableAt ℂ (chartAt ℂ y ∘ p ∘ g.symm ∘ (reflPlane b).symm)
      (reflPlane b (g x)) := by
  cases b
  · exact d
  · change DifferentiableAt ℂ ((fun z => star ((chartAt ℂ y) (p z))) ∘ g.symm) (g x) at d
    change DifferentiableAt ℂ (fun z => (chartAt ℂ y) (p (g.symm (star z)))) (star (g x))
    simpa only [Function.comp_def,star_star] using d.star_star


/-- The local ratio is independent of the target chart. Glue it on the
entire parameter domain before using the common plane solution. -/
theorem SurfaceSobolevQC.ring {u : X ≃ₜ Z} (h : SurfaceSobolevQC u) :
    ∃ K, Surface.FiniteType.RingQC K u := by
  obtain ⟨k,hk,lt,bound⟩ := h
  apply ring_of_patches lt
  intro D op conn p dp ip
  obtain ⟨b,test⟩ := bound D op conn p dp ip
  let f := u ∘ p
  have c : ContinuousOn f D := u.continuous.comp_continuousOn dp.continuousOn
  have j : InjOn f D := u.injective.comp_injOn ip
  let V (y : Z) := D ∩ f ⁻¹' (chartAt ℂ y).source
  have o (y : Z) : IsOpen (V y) := c.isOpen_inter_preimage op (chartAt ℂ y).open_source
  have pair (y : Z) : ContinuousOn (chartValue f b y) (V y) ∧ InjOn (chartValue f b y) (V y) := by
    have m : MapsTo f (V y) (chartAt ℂ y).source := fun _ h => h.2
    have a := (chartAt ℂ y).continuousOn.comp (c.mono inter_subset_left) m
    have t := (chartAt ℂ y).injOn.comp (j.mono inter_subset_left) m
    cases b
    · exact ⟨a,t⟩
    · exact ⟨a.star,fun _ hx _ hy e => t hx hy (by simpa [chartValue] using congrArg star e)⟩
  choose r le reg eq using fun y => classical_ratio (o y) (pair y).1 (pair y).2 hk lt (test y)
  obtain ⟨μ,lm,join⟩ := glue_coefficient o hk lt le (by
    intro i j
    filter_upwards [eq i,eq j,(reg i).2.1,(reg j).2.1] with z a d di dj hi hj
    rw [(a hi).1,(d hj).1]
    exact chart_ratio (c.continuousAt (op.mem_nhds hi.1)) b i j hi.2 hj.2 (di hi) (dj hj))
  refine ⟨b,μ.val,lm,?_⟩
  intro ν extn
  let g := planeSolution ν
  let t := reflPlane b
  let F := f ∘ g.symm ∘ t.symm
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have e : (g.symm ∘ t.symm) (t (g x)) = x := by simp
  have cx : ContinuousAt F (t (g x)) := (c.continuousAt (op.mem_nhds hx)).comp_of_eq
    (g.symm.continuous.comp t.symm.continuous).continuousAt e
  have m : F (t (g x)) ∈ (chartAt ℂ (f x)).source := by
    change f ((g.symm ∘ t.symm) (t (g x))) ∈ _
    rw [e]
    exact mem_chart_source _ _
  have dx := straighten (o (f x)) (reg (f x)) ν (by
    filter_upwards [extn,join (f x),eq (f x)] with z a d l hz
    rw [a hz.1,d hz]
    exact (l hz).2) x ⟨hx,mem_chart_source _ _⟩
  exact ((inCharts (f := F) (p := t (g x)) (mem_chart_source _ _) m).mpr
    ⟨cx,hol_chart (f x) b g dx⟩).mdifferentiableWithinAt

/-- Qualitative equivalence on arbitrary Riemann surfaces. -/
theorem surface_ring_iff_sobolev (u : X ≃ₜ Z) :
    (∃ K, Surface.FiniteType.RingQC K u) ↔ SurfaceSobolevQC u :=
  ⟨fun ⟨_,q⟩ => surface_sobolev_of_ring q, fun h => h.ring⟩

open Thurston.Sphere
open scoped Thurston.Sphere

/-- The sphere-specific definition additionally fixes the marking orientation. -/
theorem sphere_ring_iff_sobolev (u : Y ≃ₜ Y) :
    (∃ K, SphereQuadratic.RingQC K u) ↔ PositiveMarking u ∧ SurfaceSobolevQC u := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨h.2.1,surface_sobolev_of_ring h.toFT⟩
  rintro ⟨pos,h⟩
  obtain ⟨K,q⟩ := h.ring
  exact ⟨K,SphereQuadratic.RingQC.ofFT q pos⟩

end Surface.Weyl
end
