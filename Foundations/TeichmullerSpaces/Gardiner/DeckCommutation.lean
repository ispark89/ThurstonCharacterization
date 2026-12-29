/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.WeillDescent
@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
attribute [local instance] UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic
namespace HyperbolicMotionData
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}
open Collar
variable (H : HyperbolicMotionData M)
open Surface.Beltrami

set_option maxHeartbeats 600000 in
theorem motion_commutes {η : tensors M.X} (sm : ‖η‖ < 1)
    (fix : EqOn (H.motion η) id (closure lowerDomain))
    {h : ℂ → ℂ} (real : RealMobius h)
    (deck : EqOn (H.projection ∘ h) H.projection halfPlane) (z : ℂ) :
    H.motion η (h z) = h (H.motion η z) := by
  let f := planeSolution (H.parameters.liftDisk η sm)
  have fr (x : ℂ) (hx : x.im = 0) : f x = x := fix (lower_boundary hx)
  change f (h z) = h (f z)
  cases real with
  | linear a b ha =>
    let l := (Homeomorph.mulLeft₀ (a:ℂ) (by exact_mod_cast ha.ne')).trans (Homeomorph.addRight (b:ℂ))
    have d (x : ℂ) : deriv (fun t => (a:ℂ)*t+b) x = a := by simp
    have ht (x : ℂ) (_ : x ∈ (univ : Set ℂ)) :
        ((a:ℂ)*x+b).im = ‖deriv (fun t => (a:ℂ)*t+b) x‖ * x.im := by
      rw [d]; simp [Complex.mul_im,abs_of_pos ha]
    have hol := H.deck_change (h := fun t => (a:ℂ)*t+b) sm isOpen_univ (subset_univ _)
      (by fun_prop) l.injective.injOn ht deck
    change DifferentiableOn ℂ (f.symm.trans (l.trans f)) (f '' univ) at hol
    rw [image_univ,f.surjective.range_eq,differentiableOn_univ] at hol
    obtain ⟨A,B,n,e⟩ := entire_linear _ hol
    have E (x : ℂ) : f ((a:ℂ)*x+b) = A*f x+B := by
      have t := e (f x)
      change f (l (f.symm (f x))) = _ at t
      rw [f.symm_apply_apply] at t
      exact t
    have R (x : ℂ) (hx : x.im = 0) : (a:ℂ)*x+b = A*x+B := by
      simpa only [fr x hx,fr ((a:ℂ)*x+b) (by simp [Complex.mul_im,hx])] using E x
    rw [E]
    linear_combination -f z * R 1 (by simp) + (f z - 1) * R 0 (by simp)
  | pole a b p hb =>
    have nb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne
    have sub : Collar.halfPlane ⊆ ({(p:ℂ)}ᶜ : Set ℂ) := by
      intro x hx e
      change 0 < x.im at hx
      change x = (p:ℂ) at e
      simp [e] at hx
    have inj : InjOn (poleMap a b p) ({(p:ℂ)}ᶜ : Set ℂ) := by
      intro x _ y _ eq
      exact sub_left_inj.mp (inv_injective (mul_left_cancel₀ nb (add_left_cancel eq)))
    have ht (x : ℂ) (m : x ∈ ({(p:ℂ)}ᶜ : Set ℂ)) :
        (poleMap a b p x).im = ‖deriv (poleMap a b p) x‖ * x.im := by
      rw [pole_deriv _ _ (show x ≠ (p:ℂ) from m),norm_div,norm_neg,norm_pow,
        ← Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hb]
      simp [poleMap,Complex.mul_im,Complex.inv_im]
      ring
    have hol := H.deck_change sm isClosed_singleton.isOpen_compl sub
      (fun x hx => (pole_analytic (a:ℂ) (b:ℂ) (show x ≠ (p:ℂ) from hx)).differentiableAt.differentiableWithinAt) inj ht deck
    obtain ⟨A,B,n,e⟩ := straighten_pole f a p nb hol
    have R (x : ℂ) (hx : x.im = 0) : (b:ℂ)⁻¹ * (x-p) = A*x+B := by
      have t := e x
      rw [fr x hx,fr _ (show (poleMap a b p x).im = 0 by
        simp [poleMap,Complex.mul_im,Complex.inv_im,hx]),fr a (by simp),
        poleMap,add_sub_cancel_left,mul_inv_rev,inv_inv,mul_comm] at t
      exact t
    have t := e z
    have U : A*f z+B = (b:ℂ)⁻¹ * (f z-p) := by
      linear_combination -f z * R 1 (by simp) + (f z - 1) * R 0 (by simp)
    rw [U,fr a (by simp)] at t
    suffices f (poleMap a b p z) - (a:ℂ) = poleMap a b p (f z) - a from sub_left_inj.mp this
    apply inv_injective
    rw [t,poleMap,add_sub_cancel_left,mul_inv_rev,inv_inv,mul_comm]

theorem motion_upper {η : tensors M.X} (sm : ‖η‖ < 1)
    (fix : EqOn (H.motion η) id (closure lowerDomain)) (z : ℂ) :
    H.motion η z ∈ halfPlane ↔ z ∈ halfPlane := by
  have e (x : ℂ) (hx : x ∉ halfPlane) : H.motion η x = x := by
    have le : x.im ≤ 0 := not_lt.mp hx
    exact fix (le.eq_or_lt.elim (fun h => lower_boundary h) (fun h => subset_closure h))
  constructor
  · intro u
    by_contra hz
    exact hz (by rwa [e z hz] at u)
  · intro hz
    by_contra u
    have m : Injective (H.motion η) := (planeSolution (H.parameters.liftDisk η sm)).injective
    exact u ((m (e _ u)).symm ▸ hz)

theorem quotient_homeo {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) (onto : Surjective p) (f : E ≃ₜ E)
    (same : ∀ x y, p x = p y ↔ p (f x) = p (f y)) :
    ∃ g : X ≃ₜ X, ∀ x, g (p x) = p (f x) := by
  let g (x : X) := p (f (surjInv onto x))
  let k (x : X) := p (f.symm (surjInv onto x))
  have e (x : E) : g (p x) = p (f x) := (same _ _).mp (surjInv_eq onto _)
  have d (x : E) : k (p x) = p (f.symm x) := by
    apply (same _ _).mpr
    simp [surjInv_eq]
  have q := cov.isOpenMap.isQuotientMap cov.continuous onto
  exact ⟨{ toFun := g
           invFun := k
           left_inv := by rintro x; obtain ⟨y,rfl⟩ := onto x; rw [e,d,f.symm_apply_apply]
           right_inv := by rintro x; obtain ⟨y,rfl⟩ := onto x; rw [d,e,f.apply_symm_apply]
           continuous_toFun := q.continuous_iff.mpr
             ((cov.continuous.comp f.continuous).congr fun x => (e x).symm)
           continuous_invFun := q.continuous_iff.mpr
             ((cov.continuous.comp f.symm.continuous).congr fun x => (d x).symm) },e⟩

theorem punctured_descent {η : tensors M.X} (sm : ‖η‖ < 1)
    (fix : EqOn (H.motion η) id (closure lowerDomain)) :
    ∃ g : H.model.X ≃ₜ H.model.X, ∀ z ∈ halfPlane,
      g (H.cover.proj z) = H.cover.proj (H.motion η z) := by
  let f := planeSolution (H.parameters.liftDisk η sm)
  have up (z : ℂ) : f z ∈ halfPlane ↔ z ∈ halfPlane := H.motion_upper sm fix z
  have inv (z : halfPlane) : f.symm z ∈ halfPlane :=
    (up _).mp (by rw [f.apply_symm_apply]; exact z.property)
  let F : halfPlane ≃ₜ halfPlane := {
    toFun := fun z => ⟨f z,(up _).mpr z.property⟩
    invFun := fun z => ⟨f.symm z,inv z⟩
    left_inv := fun z => Subtype.ext (f.symm_apply_apply z)
    right_inv := fun z => Subtype.ext (f.apply_symm_apply z)
    continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (f.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  let p (z : halfPlane) := H.cover.proj z
  have onto : Surjective p := by
    intro x
    obtain ⟨z,hz,h⟩ := H.cover.onto x
    exact ⟨⟨z,hz⟩,h⟩
  have eq (x y : halfPlane) : p x = p y ↔ H.projection x = H.projection y :=
    ⟨fun e => congrArg (fun t => M.f (H.model.mark t).val) e,
      fun e => H.model.mark.injective (Subtype.ext (M.f.injective e))⟩
  have same (x y : halfPlane) : p x = p y ↔ p (F x) = p (F y) := by
    rw [eq,eq]
    constructor
    · intro t
      obtain ⟨h,r,d,e⟩ := H.deck_transitive x.property y.property t
      change H.projection (H.motion η x) = H.projection (H.motion η y)
      rw [← e,H.motion_commutes sm fix r d]
      exact d ((F y).property)
    · intro t
      obtain ⟨h,r,d,e⟩ := H.deck_transitive (F x).property (F y).property t
      have u : h y = x.val := f.injective ((H.motion_commutes sm fix r d y).trans e)
      rw [← u]
      exact d y.property
  obtain ⟨g,e⟩ := quotient_homeo H.cover.covering onto F same
  exact ⟨g,fun z hz => e ⟨z,hz⟩⟩

end HyperbolicMotionData
end Teichmuller.Gardiner
end
