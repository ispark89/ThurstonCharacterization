/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.BigonRemoval
public import Foundations.TeichmullerSpaces.Sheets

@[expose] public section
open Surface.Bigon Surface.Curves
/-! # A regular radial level is topologically transverse to a cylinder core

In a local holomorphic cylinder parameter w the two real coordinates
are the squared radial error and the imaginary part of w. The horizontal
derivative hypothesis makes this coordinate change locally invertible.
-/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere Manifold ContDiff
noncomputable section
namespace Surface.Intersection
open SphereQuadratic

private theorem regular_level_chart (F : ℂ → ℝ) (x : ℝ) (r : ℝ)
    (smooth : ContDiffAt ℝ 1 F x) (reg : deriv (fun t : ℝ => F t) x ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), (x:ℂ) ∈ e.source ∧
      ∀ z, e z = (F z - r ^ 2, z.im) := by
  let L := fderiv ℝ F x
  have dF : HasFDerivAt F L x := (smooth.differentiableAt one_ne_zero).hasFDerivAt
  have d : HasStrictFDerivAt F L x := smooth.hasStrictFDerivAt dF one_ne_zero
  have nonzero : L 1 ≠ 0 := by
    have dd : HasDerivAt (fun t : ℝ => F t) (L 1) x := by
      have ider : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
        exact (hasDerivAt_id' (x:ℂ)).comp_ofReal
      exact dF.comp_hasDerivAt x ider
    rwa [← dd.deriv]
  let M : ℂ →L[ℝ] (ℝ × ℝ) := L.prod Complex.imCLM
  have inj : M.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have eq : (L z,z.im) = (0,0) := hz
    have hz0 : z.re • (1 : ℂ) = z := by
      rw [Complex.real_smul,mul_one]
      exact Complex.ext rfl (Prod.mk.inj eq).2.symm
    have prod : z.re * L 1 = 0 := by
      rw [← smul_eq_mul,← map_smul,hz0]
      exact (Prod.mk.inj eq).1
    exact Complex.ext ((mul_eq_zero.mp prod).resolve_right nonzero) (Prod.mk.inj eq).2
  have sur : M.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod,Complex.finrank_real_complex])).mp (LinearMap.ker_eq_bot.mp inj)
  let m := ContinuousLinearEquiv.ofBijective M inj sur
  let G : ℂ → ℝ × ℝ := fun z => (F z - r ^ 2,z.im)
  have der : HasStrictFDerivAt G (m : ℂ →L[ℝ] (ℝ × ℝ)) x := by
    unfold m
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (d.sub_const (r^2)).prodMk Complex.imCLM.hasStrictFDerivAt
  exact ⟨der.toOpenPartialHomeomorph G,der.mem_toOpenPartialHomeomorph_source,fun _ => rfl⟩

private theorem strip_core_iff {P : Set Y} (A : Cylinder P) {w : ℂ} (hw : w ∈ strip A.h) :
    A.g w ∈ A.core ↔ w.im = 0 := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk⟩ := (A.embedded w hw _ (Sheets.real_in A t)).mp ht.symm
    simp [hk]
  · intro h
    exact ⟨w.re,congrArg A.g (Complex.ext rfl h.symm)⟩

/-- A regular value of the squared radial coordinate along a cylinder
core gives a chart in which the core and the round circle are the two
axes. This applies to the entire intersection without a finiteness
assumption. -/
theorem regular_crossing {P : Set Y} (A : Cylinder P) {r : ℝ} (hr : 0 < r)
    (reg : ∀ x : ℝ, ∀ z : ℂ, A.g x = (z:Y) → ‖z‖ = r →
      deriv (fun t : ℝ => ‖south (A.g t)‖ ^ 2) x ≠ 0) :
    CrossesLocally A.core (OnePoint.some '' Metric.sphere (0:ℂ) r) := by
  rintro _ ⟨⟨x,rfl⟩,⟨z,hz,eq⟩⟩
  change (z : Y) = A.g x at eq
  have norm := mem_sphere_zero_iff_norm.mp hz
  have hd := reg x z eq.symm norm
  let f : ℂ → ℂ := south ∘ A.g
  have atx : A.g x ∈ south.source := by rw [south_source,← eq]; exact OnePoint.coe_ne_infty _
  have op : IsOpen (strip A.h) := Collar.Strip.isOpen _
  have hx := Sheets.real_in A x
  have an : AnalyticAt ℂ f x := by
    have h := Collar.analytic_at_chart op A.hol hx (z:Y) (by rw [chart_coe]; exact atx)
    rw [chart_coe] at h
    exact h
  have fd : deriv f (x:ℂ) ≠ 0 := by
    intro h
    apply hd
    have d : HasDerivAt (fun t : ℝ => ‖south (A.g t)‖ ^ 2)
        (2 * inner ℝ (f x) (deriv f (x : ℂ))) x :=
      an.hasStrictDerivAt.hasDerivAt.comp_ofReal.norm_sq
    rw [d.deriv,h,inner_zero_right,mul_zero]
  have strict := an.hasStrictDerivAt.hasStrictFDerivAt_equiv fd
  let u := strict.toOpenPartialHomeomorph f
  have ux : (x:ℂ) ∈ u.source := strict.mem_toOpenPartialHomeomorph_source
  let v := u.trans south.symm
  have vx : (x:ℂ) ∈ v.source := ⟨ux,south.map_source atx⟩
  have agrees (w : ℂ) (h : A.g w ∈ south.source) : v w = A.g w :=
    south.left_inv h
  have cont : ContDiffAt ℝ 1 f x := (an.restrictScalars (𝕜 := ℝ)).contDiffAt
  obtain ⟨E,ex,form⟩ := regular_level_chart (fun w => ‖f w‖ ^ 2) x r (cont.norm_sq ℝ) hd
  let k := v.symm.trans E
  have kx : A.g x ∈ k.source := by
    rw [← agrees _ atx]
    exact ⟨v.map_source vx,show v.symm (v x) ∈ E.source by rw [v.left_inv vx]; exact ex⟩
  have kv (w : ℂ) (hw : w ∈ v.source) : k (v w) = (‖f w‖ ^ 2 - r ^ 2,w.im) := by
    unfold k
    rw [OpenPartialHomeomorph.trans_apply,v.left_inv hw,form]
  have near : ∀ᶠ w in 𝓝 (x:ℂ), A.g w ∈ south.source :=
    (A.hol.mdifferentiableAt (op.mem_nhds hx)).continuousAt.eventually
      (south.open_source.mem_nhds atx)
  have transfer : 𝓝 (A.g x) = Filter.map v (𝓝 (x:ℂ)) := by
    rw [v.map_nhds_eq vx, agrees _ atx]
  refine ⟨k,kx,?_,?_,?_⟩
  · change k (A.g x) = (0,0)
    rw [← agrees _ atx,kv _ vx]
    simp [f,← eq,south_coe,norm]
  · rw [transfer,eventually_map]
    filter_upwards [v.open_source.mem_nhds vx,op.mem_nhds hx,near] with w hw hs hm
    rw [kv _ hw,agrees _ hm]
    exact strip_core_iff A hs
  · rw [transfer,eventually_map]
    filter_upwards [v.open_source.mem_nhds vx,near] with w hw hm
    rw [kv _ hw,agrees _ hm]
    change A.g w ∈ OnePoint.some '' Metric.sphere (0:ℂ) r ↔ ‖f w‖ ^ 2 - r ^ 2 = 0
    rw [sub_eq_zero,sq_eq_sq₀ (norm_nonneg _) hr.le]
    constructor
    · rintro ⟨a,ha,ea⟩
      simp only [f,comp_apply,← ea,south_coe]
      exact mem_sphere_zero_iff_norm.mp ha
    · intro h
      exact ⟨f w,mem_sphere_zero_iff_norm.mpr h,south.left_inv hm⟩

end Surface.Intersection
end
