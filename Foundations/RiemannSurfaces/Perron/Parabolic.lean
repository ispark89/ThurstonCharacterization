/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.ParabolicLimit
public import Foundations.RiemannSurfaces.Perron.BoundedImage
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

omit [T2Space X] in
lemma plane_inverse (f : X ≃ₜ ℂ) (d : Hol f univ)
    (j : OpenPartialHomeomorph X ℂ) (hj : j ∈ atlas ℂ X)
    (z : ℂ) (m : f.symm z ∈ j.source) : AnalyticAt ℂ (j ∘ f.symm) z := by
  have o := j.open_source.preimage f.symm.continuous
  have a : DifferentiableOn ℂ (j ∘ f.symm) (f.symm ⁻¹' j.source) := by
    intro w t
    have u := j.map_source (show f.symm w ∈ j.source from t)
    have q := d j hj _ u (mem_univ _)
    have inj : InjOn (f ∘ j.symm) j.target :=
      fun _ x _ y e => j.symm.injOn x y (f.injective e)
    have n := Surface.SphereQuadratic.derivative_of_injective q (j.open_target.mem_nhds u) inj
    have l : ∀ᶠ y in 𝓝 w, (f ∘ j.symm) ((j ∘ f.symm) y) = y := by
      filter_upwards [o.mem_nhds t] with y hy
      exact (congrArg f (j.left_inv hy)).trans (f.apply_symm_apply _)
    exact (HasDerivAt.of_local_left_inverse ((j.continuousAt t).comp f.symm.continuous.continuousAt)
      q.differentiableAt.hasDerivAt n l).differentiableAt.differentiableWithinAt
  exact a.analyticAt (o.mem_nhds m)

def LiouvilleProperty (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∀ h : X → ℂ, Hol h univ → (∀ x, ‖h x‖ ≤ 1) → ∀ x y, h x = h y

variable [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X] [SecondCountableTopology X]
    [NoncompactSpace X]

theorem parabolic_uniformization (p : X) (li : LiouvilleProperty X) :
    ∃ f : X ≃ₜ ℂ, Hol f univ ∧ f p = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ z, f.symm z ∈ j.source → AnalyticAt ℂ (j ∘ f.symm) z := by
  obtain ⟨e,he,z,s⟩ := normalized p
  let a := (@noncompact_exhaustion X _ _ (expanded X) expanded_manifold _ _ _ p).some
  obtain ⟨g,d,i,q,nc⟩ := @DiskExhaustion.planar_embedding X _ (expanded X) p a e he
    (s (mem_closedBall_self (by norm_num))) z _ _
  have h : Hol g univ := fun j hj => d j (into_expanded hj)
  have op := h.open_map nc
  have sur : Function.Surjective g := by
    apply range_eq_univ.mp
    by_contra bad
    have emb := (IsOpenEmbedding.of_continuous_injective_isOpenMap h.cont i op).isEmbedding
    have sc : IsSimplyConnected (range g) :=
      emb.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨F,b,j,r⟩ := bounded_image op.isOpen_range sc bad
    have df : DifferentiableOn ℂ F (range g) :=
      fun _ u => (differentiableAt_of_deriv_ne_zero (r _ u)).differentiableWithinAt
    have c : Hol (F ∘ g) univ := by
      intro k hk w hw y
      exact (df.analyticAt (op.isOpen_range.mem_nhds (mem_range_self (k.symm w)))).comp (f := g ∘ k.symm)
        (h k hk w hw y)
    have l := li _ c (fun x => (mem_ball_zero_iff.mp (b (mem_range_self x))).le)
    exact nc (fun x y => j (mem_range_self x) (mem_range_self y) (l x y))
  let f := (Equiv.ofBijective g ⟨i,sur⟩).toHomeomorphOfContinuousOpen h.cont op
  exact ⟨f,h,q,plane_inverse f h⟩

theorem noncompact_uniformization (p : X) :
    (∃ f : X ≃ₜ ℂ, Hol f univ ∧ f p = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ z, f.symm z ∈ j.source → AnalyticAt ℂ (j ∘ f.symm) z) ∨
    (∃ f : X ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f p).val = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ w ∈ ball (0:ℂ) 1, back f w ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) w) := by
  by_cases l : LiouvilleProperty X
  · exact Or.inl (parabolic_uniformization p l)
  unfold LiouvilleProperty at l
  push Not at l
  obtain ⟨h,d,b,x,y,n⟩ := l
  exact Or.inr (hyperbolic_uniformization p d b (fun q => n (q x y)))

end Uniformization.Perron
