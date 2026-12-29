/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DeckConjugate
public import Foundations.TeichmullerSpaces.Gardiner.WeillEquivariance
@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)
open Surface.Beltrami

theorem deck_change {η : tensors M.X} (sm : ‖η‖ < 1) {D : Set ℂ} (op : IsOpen D)
    (sub : Collar.halfPlane ⊆ D) {h : ℂ → ℂ}
    (hol : DifferentiableOn ℂ h D) (inj : InjOn h D)
    (ht : ∀ z ∈ D, (h z).im = ‖deriv h z‖ * z.im)
    (deck : EqOn (H.projection ∘ h) H.projection Collar.halfPlane) :
    let f := planeSolution (H.parameters.liftDisk η sm)
    DifferentiableOn ℂ (f ∘ h ∘ f.symm) (f '' D) := by
  have reg (z : ℂ) (hz : z ∈ D) : deriv h z ≠ 0 :=
    Surface.SphereQuadratic.derivative_of_injective (hol.analyticAt (op.mem_nhds hz))
      (op.mem_nhds hz) inj
  have maps : MapsTo h Collar.halfPlane Collar.halfPlane := by
    intro z hz
    change 0 < (h z).im
    rw [ht z (sub hz)]
    exact mul_pos (norm_pos_iff.mpr (reg z (sub hz))) hz
  have eq := H.parameters.lift_equivariant η (isOpen_lt continuous_const Complex.continuous_im)
    (hol.mono sub) (inj.mono sub) maps deck
  have zero := (H.parameters.lift_matches η).1
  apply affine_change op hol inj
  filter_upwards [eq,zero,ae_preimage_on_regular h (ae_iff.mp zero)] with z e a b hz
  by_cases u : z ∈ Collar.halfPlane
  · exact e u
  have no : h z ∉ Collar.halfPlane := by
    change ¬ 0 < (h z).im
    rw [ht z hz]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (not_lt.mp u))
  have v := not_not.mp (b ⟨_,(hol.analyticAt (op.mem_nhds hz)).hasStrictDerivAt,reg z hz⟩)
  change H.parameters.liftFun η z = H.parameters.liftFun η (h z) * _ / _
  rw [a u,v no,zero_mul,zero_div]

theorem schwarz_deck {η : tensors M.X} (sm : ‖η‖ < 1) {h k : ℂ → ℂ} {z : ℂ}
    (hz : z.im < 0) (hu : (h z).im < 0) (a : AnalyticAt ℂ h z) (n : deriv h z ≠ 0)
    (s : schwarz h z = 0) (b : AnalyticAt ℂ k (H.motion η (h z)))
    (m : deriv k (H.motion η (h z)) ≠ 0) (t : schwarz k (H.motion η (h z)) = 0)
    {A B : ℂ} (na : A ≠ 0) (eq : k ∘ (H.motion η ∘ h) = (fun x => A*x+B) ∘ H.motion η) :
    H.bers η z = H.bers η (h z) * deriv h z ^ 2 := by
  have f := (H.motion_lower η sm).analyticAt (lower_open.mem_nhds hz)
  have g := (H.motion_lower η sm).analyticAt (lower_open.mem_nhds hu)
  have d := H.motion_lower_deriv_ne η sm hu
  have e : deriv (H.motion η ∘ h) z ≠ 0 := by
    rw [deriv_comp z g.differentiableAt a.differentiableAt]
    exact mul_ne_zero d n
  have l : AnalyticAt ℂ (fun x => A*x+B) (H.motion η z) := by fun_prop
  have r : deriv (fun x => A*x+B) (H.motion η z) ≠ 0 := by simpa using na
  have E := congrArg (fun F => schwarz F z) eq
  rw [schwarz_comp (g.comp a) b e m,schwarz_comp f l (H.motion_lower_deriv_ne η sm hz) r,
    schwarz_comp a g n d,s,schwarz_affine] at E
  simp only [comp_apply,t,zero_mul,zero_add,add_zero] at E
  exact E.symm

inductive RealMobius : (ℂ → ℂ) → Prop where
  | linear (a b : ℝ) (ha : 0 < a) : RealMobius (fun z => (a:ℂ)*z+b)
  | pole (a b p : ℝ) (hb : b < 0) : RealMobius (poleMap a b p)

set_option maxHeartbeats 850000 in
theorem bers_automorphic {η : tensors M.X} (sm : ‖η‖ < 1) {h : ℂ → ℂ} (real : RealMobius h)
    (deck : EqOn (H.projection ∘ h) H.projection Collar.halfPlane)
    {z : ℂ} (hz : z.im < 0) :
    H.bers η z = H.bers η (h z) * deriv h z ^ 2 := by
  let f := planeSolution (H.parameters.liftDisk η sm)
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
    refine H.schwarz_deck (h := fun t => (a:ℂ)*t+b) (z := z) (A := A) (B := B) (k := id) sm hz ?_ (by fun_prop) ?_ (schwarz_affine _ _ _)
      analyticAt_id (by simp) (by simp [schwarz,iteratedDeriv_id]) n ?_
    · simpa [Complex.mul_im] using mul_neg_of_pos_of_neg ha hz
    · rw [d]; exact_mod_cast ha.ne'
    · funext t
      have E := e (f t)
      change f (l (f.symm (f t))) = _ at E
      rw [f.symm_apply_apply] at E
      exact E
  | pole a b p hb =>
    have nb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne
    have nz : z ≠ (p:ℂ) := by intro e; simp [e] at hz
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
    have nd : deriv (poleMap a b p) z ≠ 0 := by
      rw [pole_deriv _ _ nz]
      exact div_ne_zero (neg_ne_zero.mpr nb) (pow_ne_zero _ (sub_ne_zero.mpr nz))
    have m : f (poleMap a b p z) ≠ f a := by
      apply f.injective.ne
      simp [poleMap,nb,sub_ne_zero.mpr nz]
    refine H.schwarz_deck (h := poleMap a b p) (z := z) (A := A) (B := B) (k := poleMap 0 1 (f a)) sm hz ?_ (pole_analytic _ _ nz) nd
      (schwarz_pole _ nb nz) (pole_analytic _ _ m) ?_ (schwarz_pole _ one_ne_zero m) n ?_
    · rw [ht z nz]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr nd) hz
    · change deriv (poleMap 0 1 (f a)) (f (poleMap a b p z)) ≠ 0
      rw [pole_deriv _ _ m]
      exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ (sub_ne_zero.mpr m))
    · funext x
      change 0 + 1 * (f (poleMap a b p x) - f a)⁻¹ = A * f x + B
      rw [one_mul,zero_add,e]

theorem weill_automorphic {η : tensors M.X} (sm : ‖η‖ < 1) {h : ℂ → ℂ} (real : RealMobius h)
    (deck : EqOn (H.projection ∘ h) H.projection Collar.halfPlane)
    {z : ℂ} (hz : 0 < z.im) :
    Weill.aw (H.bers η) z = Weill.aw (H.bers η) (h z) * conj (deriv h z) / deriv h z := by
  have e := H.bers_automorphic sm real deck (z := conj z) (by simp [hz])
  have aux : deriv h z ≠ 0 ∧ (h z).im = ‖deriv h z‖ * z.im ∧
      h (conj z) = conj (h z) ∧ deriv h (conj z) = conj (deriv h z) := by
    cases real with
    | linear a b ha =>
      simp [Complex.mul_im,abs_of_pos ha,ha.ne']
    | pole a b p hb =>
      have nb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne
      have ne : z ≠ (p:ℂ) := by intro m; simp [m] at hz
      have nc : conj z ≠ (p:ℂ) := by
        intro m
        have q := congrArg Complex.im m
        simp at q
        linarith
      rw [pole_deriv _ _ ne,pole_deriv _ _ nc]
      refine ⟨div_ne_zero (neg_ne_zero.mpr nb) (pow_ne_zero _ (sub_ne_zero.mpr ne)),?_,?_,?_⟩
      · rw [norm_div,norm_neg,norm_pow,← Complex.normSq_eq_norm_sq,Complex.norm_real,
          Real.norm_eq_abs,abs_of_neg hb]
        simp [poleMap,Complex.mul_im,Complex.inv_im]
        ring
      · simp [poleMap]
      · simp
  rw [aux.2.2.1,aux.2.2.2] at e
  exact Weill.equivariant aux.1 aux.2.1 e

end HyperbolicMotionData
end Teichmuller.Gardiner
end
