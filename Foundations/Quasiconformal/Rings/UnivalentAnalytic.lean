/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.AnalyticQC
public import Foundations.Quasiconformal.Rings.UnitRigidity
public import Foundations.Quasiconformal.Weyl.SurfaceSign

@[expose] public section
open Quasiconformal.Rings
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Rings
open Surface.Weyl
open Beltrami

variable {X Z : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]


/-- The analytic tests restricted to injective holomorphic parameters. -/
def UnivalentAnalytic (k : ℝ) (u : X ≃ₜ Z) : Prop :=
  ∀ (D : Set ℂ), IsOpen D → IsPreconnected D →
    ∀ (p : ℂ → X), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D → InjOn p D →
      ∃ b : Bool, ∀ y : Z, AnalyticPatch k (D ∩ (u ∘ p) ⁻¹' (chartAt ℂ y).source)
        (chartValue (u ∘ p) b y)

/-- The only pointwise estimate needed on an oriented planar patch. -/
def PlanarBound (K k : ℝ) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → ℂ}, RingOn K D f → IsOpen D →
    ContinuousOn f D → InjOn f D → ∀ x ∈ D, DifferentiableAt ℝ f x →
    0 ≤ jac (fderiv ℝ f x) → ‖dbar (fderiv ℝ f x)‖ ≤ k * ‖dz (fderiv ℝ f x)‖

variable {u : X ≃ₜ Z} {K k : ℝ}

/-- One orientation works simultaneously in all target charts. -/
theorem univalent_of_planar_bound (q : Surface.FiniteType.RingQC K u)
    (bd : PlanarBound K k) : UnivalentAnalytic k u := by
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
      (pos : ∀ᵐ z, z ∈ V y → 0 ≤ jac (fderiv ℝ g z)) : AnalyticPatch k (V y) g := by
    have a := rg.admissible (o y) cg ig
    refine ⟨a.sobolev (o y),?_⟩
    filter_upwards [pos,a.2.1] with z h d hz
    exact ⟨d hz, bd rg (o y) cg ig z hz (d hz) (h hz)⟩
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



theorem univalent_of_ring (q : Surface.FiniteType.RingQC K u) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ UnivalentAnalytic k u := by
  obtain ⟨k,h,l,b⟩ := uniform_dilatation q.1
  exact ⟨k,h,l,univalent_of_planar_bound q b⟩

theorem univalent_of_ring_one (q : Surface.FiniteType.RingQC 1 u) :
    UnivalentAnalytic 0 u := by
  apply univalent_of_planar_bound q
  intro D f r o c i x hx d j
  simp [r.unit_dbar o c i x hx d j]

end Quasiconformal.Rings
end
