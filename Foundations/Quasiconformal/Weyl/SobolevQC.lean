/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SobolevCore
public import Foundations.Quasiconformal.Rings.DerivativeBound
public import Foundations.Quasiconformal.Weyl.JacobianSign
public import Foundations.Quasiconformal.Rings.ConjugateRing
public import Foundations.Quasiconformal.Weyl.RingRegularity
public import Foundations.Quasiconformal.Beltrami.PlanePatch
public import Foundations.Quasiconformal.Weyl.WeakCoefficient

@[expose] public section
open Quasiconformal.Rings

/-! # Equivalence of the ring and weak analytic definitions on planar domains

The ring definition permits both orientations. The analytic definition uses
only weak partial derivatives and the positive orientation. The constants in
the equivalences are existential, with no assertion of sharp distortion. -/
open Set Filter MeasureTheory Complex Topology
open scoped ComplexConjugate
noncomputable section
namespace Surface.Weyl
open Beltrami

variable {D : Set ℂ} {f g w X Y : ℂ → ℂ} {K : ℝ}

/-- The positive, weak analytic definition. Neither classical a.e.
differentiability nor a modulus condition is an input. -/
def SobolevQC (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ContinuousOn f D ∧ InjOn f D ∧ ∃ X Y : ℂ → ℂ, Sobolev D f X Y ∧
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ᵐ z, z ∈ D →
      ‖(X z + I * Y z)/2‖ ≤ k * ‖(X z - I * Y z)/2‖

theorem sobolev_of_ring (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D)
    (q : Quasiconformal.Rings.RingOn K D f) (pos : ∀ᵐ z, z ∈ D → 0 ≤ jac (fderiv ℝ f z)) :
    SobolevQC D f := by
  have a := q.admissible op cf inj
  obtain ⟨k,hk,lt,b⟩ := q.dilatation op cf inj
  refine ⟨cf,inj,_,_,a.sobolev op,k,hk,lt,?_⟩
  filter_upwards [a.2.1,pos] with z dz' p hz
  exact b z hz (dz' hz) (p hz)


private theorem star_inj (h : InjOn f D) : InjOn (fun z => star (f z)) D :=
  fun _ hx _ hy e => h hx hy (by simpa using congrArg star e)

theorem sobolev_or_conj_of_ring (op : IsOpen D) (conn : IsPreconnected D)
    (cf : ContinuousOn f D) (inj : InjOn f D) (q : Quasiconformal.Rings.RingOn K D f) :
    SobolevQC D f ∨ SobolevQC D (fun z => star (f z)) := by
  rcases sign_of_embedding op conn cf inj (fun ou inc => q.open_image op ou inc) with h|h
  · exact .inl (sobolev_of_ring op cf inj q (Eventually.of_forall h))
  right
  apply sobolev_of_ring op cf.star (star_inj inj) q.conj
  filter_upwards [(q.admissible op cf inj).2.1] with z df hz
  have d := (Complex.conjCLE.hasFDerivAt.comp z (df hz).hasFDerivAt).fderiv
  change 0 ≤ jac (fderiv ℝ (Complex.conjCLE ∘ f) z)
  rw [d]
  have a := h z hz
  simp [jac, Complex.mul_im] at a ⊢
  linarith

private theorem change_range {z : ℂ} (d : DifferentiableAt ℂ w (g z))
    (dg : DifferentiableAt ℝ g z) {μ : ℂ}
    (e : dbar (fderiv ℝ g z) = μ * dz (fderiv ℝ g z)) :
    dbar (fderiv ℝ (w ∘ g) z) = μ * dz (fderiv ℝ (w ∘ g) z) := by
  let b := deriv w (g z)
  let B := (ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ
  have db : HasFDerivAt w B (g z) := d.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [(db.comp z dg.hasFDerivAt).fderiv]
  have app (x : ℂ) : (B.comp (fderiv ℝ g z)) x = fderiv ℝ g z x * b := rfl
  simp only [dz,dbar,app] at e ⊢
  linear_combination b * e


/-- Use the normalized plane solution for the coefficient obtained from
the weak partials. Holomorphic postcomposition then gives the ring bound
and the classical a.e. Beltrami equation with the original coefficient. -/
theorem WeakBound.classical (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D)
    {k : ℝ} (hk : 0 ≤ k) (hlt : k < 1) (h : WeakBound k D f) :
    (∃ K, Quasiconformal.Rings.RingOn K D f) ∧ ∀ᵐ z, z ∈ D →
      0 ≤ jac (fderiv ℝ f z) ∧ ‖dbar (fderiv ℝ f z)‖ ≤ k * ‖dz (fderiv ℝ f z)‖ := by
  obtain ⟨X,Y,hf,bd⟩ := h
  obtain ⟨μ,mk,hb⟩ := hf.coefficient op hk hlt bd
  let g := planeSolution μ
  let w := f ∘ g.symm
  have e : w ∘ g = f := by ext z; simp [w]
  obtain ⟨K,q,cg,ig⟩ := plane_patch μ (D := D) differentiableOn_id (injOn_id _)
  change Quasiconformal.Rings.RingOn K D g at q
  have hg := q.admissible op cg ig
  have sm : ∀ᵐ z : ℂ, ‖μ.val z‖ < 1 :=
    (ae_bound μ.val).mono fun _ a => a.trans_lt (mem_ball_zero_iff.mp μ.property)
  have sol : ∀ᵐ z : ℂ, DifferentiableAt ℝ g z ∧
      dbar (fderiv ℝ g z) = μ.val z * dz (fderiv ℝ g z) := (solves μ).2
  have dw := hf.factor op cf hg g.injective.injOn (fun ou _ => g.isOpenMap _ ou)
    (w := w) (fun z _ => congrFun e z) (μ := μ.val) (by
      filter_upwards [hb,sm,sol] with z a b c hz
      exact ⟨b,a hz,c.2⟩)
  have iw : InjOn w (g '' D) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg g (inj hx hy (by simpa [w] using h))
  have hol : DifferentiableOn ℂ w (g '' D) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (dw z hz).differentiableWithinAt
  refine ⟨⟨K,e ▸ q.post hol iw⟩,?_⟩
  filter_upwards [sol,sm,ae_bound μ.val] with z h b lm hz
  have a := change_range (dw z hz) h.1 h.2
  rw [e] at a
  refine ⟨(jac_control b a).1,?_⟩
  rw [a,norm_mul]
  exact mul_le_mul_of_nonneg_right (lm.trans mk) (norm_nonneg _)

theorem SobolevQC.ring (op : IsOpen D) (h : SobolevQC D f) :
    (∃ K, Quasiconformal.Rings.RingOn K D f) ∧ (∀ᵐ z, z ∈ D → 0 ≤ jac (fderiv ℝ f z)) := by
  obtain ⟨cf,inj,X,Y,hf,k,hk,hlt,bd⟩ := h
  obtain ⟨q,b⟩ := WeakBound.classical op cf inj hk hlt ⟨X,Y,hf,bd⟩
  exact ⟨q,b.mono fun _ a hz => (a hz).1⟩


/-- Positive version, also valid on disconnected open sets. -/
theorem sobolev_iff_ring (op : IsOpen D) :
    SobolevQC D f ↔ ContinuousOn f D ∧ InjOn f D ∧ (∃ K, Quasiconformal.Rings.RingOn K D f) ∧
      ∀ᵐ z, z ∈ D → 0 ≤ jac (fderiv ℝ f z) := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.ring op⟩,?_⟩
  rintro ⟨cf,inj,⟨K,q⟩,pos⟩
  exact sobolev_of_ring op cf inj q pos

/-- Equivalence on any connected open planar domain. The geometric
condition is insensitive to orientation, hence the reflected case. -/
theorem ring_iff_sobolev (op : IsOpen D) (conn : IsPreconnected D) :
    (ContinuousOn f D ∧ InjOn f D ∧ ∃ K, Quasiconformal.Rings.RingOn K D f) ↔
      SobolevQC D f ∨ SobolevQC D (fun z => star (f z)) := by
  constructor
  · rintro ⟨cf,inj,K,q⟩
    exact sobolev_or_conj_of_ring op conn cf inj q
  rintro (h|h)
  · exact ⟨h.1,h.2.1,(h.ring op).1⟩
  obtain ⟨K,q⟩ := (h.ring op).1
  exact ⟨by simpa only [star_star] using (show ContinuousOn (fun z => star (star (f z))) D from h.1.star),by simpa using star_inj h.2.1,K,by simpa using q.conj⟩

/-- The existing homeomorphism predicate, specialized to the plane. -/
theorem ringQC_iff_sobolev (e : ℂ ≃ₜ ℂ) :
    (∃ K, Surface.FiniteType.RingQC K e) ↔ SobolevQC univ e ∨ SobolevQC univ (fun z => star (e z)) := by
  rw [← ring_iff_sobolev isOpen_univ isPreconnected_univ]
  constructor
  · rintro ⟨K,lb,h⟩
    exact ⟨e.continuous.continuousOn,e.injective.injOn,K,lb,fun A _ => h A⟩
  rintro ⟨_,_,K,lb,h⟩
  exact ⟨K,lb,fun A => h A (subset_univ _)⟩

end Surface.Weyl
end
