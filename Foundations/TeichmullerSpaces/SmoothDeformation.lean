/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.FrameDerivative
public import Foundations.TeichmullerSpaces.Deformation.QuotientMetricSphere
public import Foundations.TeichmullerSpaces.Deformation.RelativeMetric
public import Foundations.Quasiconformal.Beltrami.SmoothDirections
public import Foundations.Quasiconformal.BeltramiDual
public import Foundations.TeichmullerSpaces.Deformation.LocalDuality
public import Foundations.TeichmullerSpaces.Geometry
public import Foundations.TeichmullerSpaces.InfinitesimalInput

@[expose] public section
open Teichmuller.Deformation
/-! # Smooth infinitesimal deformations on the sphere (DH §3)

The norm is the sup norm on smooth test fields. We do not complete this
space. Directions near finitely many exceptional values are unnecessary.
We obtain the tangent identification by restricting the derivative on the full
coefficient ball to smooth directions.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology MeasureTheory
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace Surface
open SphereQuadratic
namespace Beltrami

/-- Smooth test fields in the affine chart, with support disjoint from E. -/
def smoothFields (E : Set Y) : Submodule ℂ Coeff :=
  Submodule.span ℂ {μ | SmoothAway E μ}

theorem smoothFields_iff {E : Set Y} {μ : Coeff} :
    μ ∈ smoothFields E ↔ SmoothAway E μ := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    exact ⟨0,contDiff_const, hasCompactSupport_iff_eventuallyEq.mpr (Eventually.of_forall fun _ => rfl), fun _ _ => Eventually.of_forall fun _ => rfl,
      Lp.coeFn_zero _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨v,d,c,a,hv⟩ := hx
    obtain ⟨w,e,b,k,hw⟩ := hy
    refine ⟨v + w,d.add e,c.add b,fun z hz => ?_,?_⟩
    · filter_upwards [a z hz,k z hz] with t ht ht'
      simp [ht,ht']
    · exact (Lp.coeFn_add x y).trans (hv.add hw)
  | smul a x _ hx =>
    obtain ⟨v,d,c,k,hv⟩ := hx
    refine ⟨a • v,contDiff_const.smul d,c.smul_left,fun z hz => ?_,?_⟩
    · filter_upwards [k z hz] with t ht
      simp [ht]
    · exact (Lp.coeFn_smul a x).trans (hv.const_smul a)

end Beltrami
open Beltrami

set_option linter.unusedVariables false in
/-- Integration for a smooth, compactly supported Beltrami coefficient.
The former axiom 33 follows from the measurable Riemann mapping theorem.
The smoothness hypothesis is kept for compatibility with the old statement.
No parameter dependence of the solution is needed. -/
theorem External.smooth_beltrami_integration (μ : Coeff) (h : SmoothAway ∅ μ)
    (small : ‖μ‖ < 1) :
    ∃ w : SphereMarking Y, Solves μ w.val ∧ Normalized w.val := by
  let m : Disk := ⟨μ, mem_ball_zero_iff.mpr small⟩
  exact ⟨solution m, solves m, normalized m⟩

namespace Beltrami

/-- Choose solutions only for smooth test directions, using the identity
for the undeformed sphere. -/
theorem smooth_family (E : Set Y) :
    ∃ w : smoothFields E → SphereMarking Y, (w 0).val = Homeomorph.refl Y ∧
      ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val := by
  classical
  have all (v : smoothFields E) : ∃ f : SphereMarking Y,
      (v = 0 → f.val = Homeomorph.refl Y) ∧
      (‖v‖ < 1 → Solves v.val f.val ∧ Normalized f.val) := by
    by_cases hv : v = 0
    · subst v
      refine ⟨⟨Homeomorph.refl _,positiveId⟩,fun _ => rfl,fun _ =>
        ⟨⟨⟨1,RingQC.ofFT (Surface.FiniteType.RingQC.refl _) positiveId⟩,?_⟩,rfl,rfl,rfl⟩⟩
      change Equation (0 : Coeff) (Homeomorph.refl Y)
      have e : affine (Homeomorph.refl Y) = id := by ext z; simp [affine]
      unfold Equation
      rw [e]
      filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)] with z hz
      refine ⟨differentiableAt_id,?_⟩
      change (0 : Coeff) z = 0 at hz
      simp [dbar,Complex.I_mul_I]
    by_cases sm : ‖v‖ < 1
    · obtain ⟨f,d,c,_,eq⟩ := smoothFields_iff.mp v.property
      obtain ⟨w,hw⟩ := External.smooth_beltrami_integration v.val ⟨f,d,c,by simp,eq⟩ sm
      exact ⟨w,fun h => (hv h).elim, fun _ => hw⟩
    exact ⟨⟨Homeomorph.refl _,positiveId⟩,fun _ => rfl,fun h => (sm h).elim⟩
  choose w hw using all
  exact ⟨w,(hw _).1 rfl,(Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).mono
    fun v h => (hw v).2 (mem_ball_zero_iff.mp h)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
def postmark (A : Frame S) (w : SphereMarking Y) : Frame S :=
  ⟨A.a.trans w.val,((Positive.of_marking A.pos).trans (Positive.of_marking w.property)).marking⟩

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]
def smoothPoint (P : Set S) (A : Frame S) {E : Set Y} (w : smoothFields E → SphereMarking Y)
    (v : smoothFields E) : TeichmullerSpace S P :=
  TeichmullerSpace.mk ((postmark A (w v)).pos.marked P)

theorem smooth_origin (P : Set S) (A : Frame S) {E : Set Y} (w : smoothFields E → SphereMarking Y)
    (e : (w 0).val = Homeomorph.refl Y) :
    smoothPoint P A w 0 = TeichmullerSpace.mk (A.pos.marked P) := by
  have eq : postmark A (w 0) = A := by
    have h : w 0 = (⟨Homeomorph.refl _, positiveId⟩ : SphereMarking Y) := Subtype.ext e
    rw [h]
    rfl
  exact congrArg (fun a : Frame S => TeichmullerSpace.mk (a.pos.marked P)) eq
end Beltrami

/-! We use the normalized moduli map from Geometry. Quadratic differentials
carry the DH area norm, and tangent vectors carry the operator norm on
the complex dual. -/

namespace FiniteType
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S}

/-- Exactly the coordinate property supplied by the normalized moduli theorem. -/
def NormalizedModuliCoordinates (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (c : TeichmullerSpace S P → Model 0 P) : Prop :=
  let := metric fin ft
  IsLocalHomeomorph c ∧
    (3 ≤ P.ncard → ∃ o : LabelOrder P, ∀ x, ∃ A, o.Presents A x (c x))

end FiniteType

namespace SphereQuadratic
variable {P : Set Y}

/-- The DH cotangent norm, with the previously proved norm axioms. -/
@[instance_reducible] def cotangentGroup (hp : P.Finite) : NormedAddCommGroup (Q P) :=
  letI : Norm (Q P) := ⟨dhNorm⟩
  NormedAddCommGroup.ofCore (dhCore hp)

@[instance_reducible] def cotangentSpace (hp : P.Finite) :
    letI := cotangentGroup hp
    NormedSpace ℂ (Q P) :=
  letI := cotangentGroup hp
  NormedSpace.ofCore (dhCore hp)

/-- The norm in the complex dual can be tested using real parts, since
the phase of a vector may be changed without increasing its norm. -/
theorem dual_norm_iff (hp : P.Finite) :
    letI := cotangentGroup hp
    letI := cotangentSpace hp
    ∀ (f : Q P →L[ℂ] ℂ) (b : ℝ), 0 ≤ b →
      (‖f‖ ≤ b ↔ ∀ q, (f q).re ≤ b * dhNorm q) := by
  let := cotangentGroup hp
  let := cotangentSpace hp
  intro f b hb
  constructor
  · intro h q
    exact (Complex.re_le_norm _).trans ((f.le_opNorm q).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg q)))
  · intro h
    apply f.opNorm_le_bound hb
    intro q
    have hq := h (phase (f q) • q)
    change (f (phase (f q) • q)).re ≤ b * ‖phase (f q) • q‖ at hq
    rw [map_smul,smul_eq_mul,phase_mul,Complex.ofReal_re,norm_smul] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg q) (phase_bound _)) hb)

end SphereQuadratic

section SplitInputs

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} (fin : P.Finite) (A : Frame S) {E : Set Y}
  (w : smoothFields E → SphereMarking Y)

/-- Continuity of smooth marked deformation at zero follows from continuity
of the measurable coefficient projection and uniqueness of MRMT solutions. -/
theorem Beltrami.smooth_projection_continuous
    (sol : ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val) :
    letI := Surface.FiniteType.metric fin (Or.inl ⟨A.a⟩)
    ContinuousAt (smoothPoint P A w) 0 := by
  let := Surface.FiniteType.metric fin (Or.inl ⟨A.a⟩)
  let f (v : smoothFields E) : Disk := inDisk v.val
  have small : ∀ᶠ v : smoothFields E in 𝓝 0, ‖v.val‖ < 1 :=
    (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self (x := (0 : smoothFields E)) one_pos)).mono
      fun _ h => mem_ball_zero_iff.mp h
  have hval : (fun v : smoothFields E => (f v).val) =ᶠ[𝓝 0] fun v => v.val :=
    small.mono fun v hv => inDisk_val (mem_ball_zero_iff.mpr hv)
  have cf : ContinuousAt f 0 :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuous_subtypeVal.continuousAt.congr_of_eventuallyEq hval)
  have cp := (disk_projection_continuous fin (⟨A.a,A.pos⟩ : SphereMarking S)).continuousAt (x := f 0)
  apply (cp.comp cf).congr_of_eventuallyEq
  filter_upwards [sol,small] with v hv hs
  have eq : (w v).val = (solution (f v)).val := by
    apply unique_solution (μ := f v) _ hv.2
    change Solves (inDisk v.val).val (w v).val
    rw [inDisk_val (mem_ball_zero_iff.mpr hs)]
    exact hv.1
  have e : w v = solution (f v) := Subtype.ext eq
  change smoothPoint P A w v = TeichmullerSpace.mk ((deform ⟨A.a,A.pos⟩ (f v)).property.marked P)
  exact congrArg (fun g : SphereMarking Y => TeichmullerSpace.mk ((postmark A g).pos.marked P)) e

/-- Differentiate on the full coefficient ball before restricting to smooth
test directions. Both derivatives use the same cotangent identification. -/
theorem smooth_tangent (fe : E.Finite)
    (sol : ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val)
    (c : TeichmullerSpace S P → Surface.FiniteType.Model 0 P)
    (hc : Surface.FiniteType.NormalizedModuliCoordinates fin (Or.inl ⟨A.a⟩) c) :
    letI := cotangentGroup (fin.image A.a)
    letI := cotangentSpace (fin.image A.a)
    ∃ (D : Coeff →L[ℂ] Surface.FiniteType.Model 0 P)
      (e : Surface.FiniteType.Model 0 P ≃L[ℂ] (Q (A.a '' P) →L[ℂ] ℂ)),
      HasStrictFDerivAt (c ∘ Surface.FiniteType.sphereProjection P A) D 0 ∧
      HasStrictFDerivAt (c ∘ smoothPoint P A w) (D.comp (smoothFields E).subtypeL) 0 ∧
      Surjective (D.comp (smoothFields E).subtypeL) ∧
      ∀ μ q, (e (D μ) q).re = 2 * test q μ 1 := by
  let := cotangentGroup (fin.image A.a)
  let := cotangentSpace (fin.image A.a)
  obtain ⟨D,d,onto,ker⟩ := frame_derivative fin A c hc.2
  have card : Surface.FiniteType.dim 0 P.ncard = (A.a '' P).ncard - 3 := by
    rw [ncard_image_of_injective _ A.a.injective]; simp [Surface.FiniteType.dim]
  obtain ⟨e,pair⟩ := dual_of_kernel (fin.image A.a) card D onto ker
  refine ⟨D,e,d,?_,smooth_onto (fin.image A.a) fe D e pair,pair⟩
  have eq : smoothPoint P A w =ᶠ[𝓝 0]
      Surface.FiniteType.sphereProjection P A ∘ (smoothFields E).subtypeL := by
    filter_upwards [sol,Metric.ball_mem_nhds (0 : smoothFields E) one_pos] with v h s
    have small : v.val ∈ Metric.ball (0 : Coeff) 1 :=
      mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp s)
    have e : w v = solution (inDisk v.val) := by
      apply Subtype.ext
      apply unique_solution (μ := inDisk v.val) _ h.2
      rw [inDisk_val small]
      exact h.1
    exact congrArg (fun g : SphereMarking Y => TeichmullerSpace.mk ((postmark A g).pos.marked P)) e
  exact (d.comp (0 : smoothFields E) (smoothFields E).subtypeL.hasStrictFDerivAt).congr_of_eventuallyEq
    (eq.fun_comp c).symm

set_option linter.unusedVariables false in
/-- (34a) Smooth Beltrami deformation is a submersion in the normalized
moduli coordinates. Strict differentiability is the uniform two-point
version of Fréchet differentiability used in the local inverse argument. -/
theorem _root_.Teichmuller.smooth_deformation_submersion
    (fe' : E.Finite) (base' : (w 0).val = Homeomorph.refl Y)
    (sol' : ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val)
    (c : TeichmullerSpace S P → Surface.FiniteType.Model 0 P)
    (hc : Surface.FiniteType.NormalizedModuliCoordinates fin (Or.inl ⟨A.a⟩) c) :
    ∃ L : smoothFields E →L[ℂ] Surface.FiniteType.Model 0 P,
      HasStrictFDerivAt (c ∘ smoothPoint P A w) L 0 ∧ Surjective L := by
  obtain ⟨D,_,_,d,s,_⟩ := smooth_tangent fin A w fe' sol' c hc
  exact ⟨_,d,s⟩

set_option linter.unusedVariables false in
/-- (34b) Identify the tangent space in these coordinates with the
complex dual of integrable quadratic differentials. The actual dual
norm formula then follows from the definition of operator norm. -/
theorem _root_.Teichmuller.infinitesimal_teichmuller_cotangent_pairing
    (fe' : E.Finite) (base' : (w 0).val = Homeomorph.refl Y)
    (sol' : ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val)
    (c : TeichmullerSpace S P → Surface.FiniteType.Model 0 P)
    (hc : Surface.FiniteType.NormalizedModuliCoordinates fin (Or.inl ⟨A.a⟩) c)
    (L : smoothFields E →L[ℂ] Surface.FiniteType.Model 0 P)
    (dL : HasStrictFDerivAt (c ∘ smoothPoint P A w) L 0)
    (onto : Surjective L) :
    letI := cotangentGroup (fin.image A.a)
    letI := cotangentSpace (fin.image A.a)
    ∃ e : Surface.FiniteType.Model 0 P ≃L[ℂ] (Q (A.a '' P) →L[ℂ] ℂ),
      ∀ (v : smoothFields E) (q : Q (A.a '' P)),
        (e (L v) q).re = 2 * test q v.val 1 := by
  let := cotangentGroup (fin.image A.a)
  let := cotangentSpace (fin.image A.a)
  obtain ⟨D,e,_,d,_,pair⟩ := smooth_tangent fin A w fe' sol' c hc
  rw [dL.hasFDerivAt.unique d.hasFDerivAt]
  exact ⟨e,fun v => pair v.val⟩

/-- (34c) The Teichmüller metric agrees to first order, uniformly for
pairs of nearby points, with the infinitesimal norm in these coordinates.
The linear identification and norm are the same as in (34b). -/
theorem _root_.Teichmuller.teichmuller_finsler_metric_comparison
    (fe' : E.Finite) (base' : (w 0).val = Homeomorph.refl Y)
    (sol' : ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val)
    (c : TeichmullerSpace S P → Surface.FiniteType.Model 0 P)
    (hc : Surface.FiniteType.NormalizedModuliCoordinates fin (Or.inl ⟨A.a⟩) c)
    (L : smoothFields E →L[ℂ] Surface.FiniteType.Model 0 P)
    (dL : HasStrictFDerivAt (c ∘ smoothPoint P A w) L 0)
    (onto : Surjective L) :
    letI := Surface.FiniteType.metric fin (Or.inl ⟨A.a⟩)
    letI := cotangentGroup (fin.image A.a)
    letI := cotangentSpace (fin.image A.a)
    ∀ (e : Surface.FiniteType.Model 0 P ≃L[ℂ] (Q (A.a '' P) →L[ℂ] ℂ)),
      (∀ (v : smoothFields E) (q : Q (A.a '' P)),
        (e (L v) q).re = 2 * test q v.val 1) →
      Teichmuller.Deformation.MetricChart (e ∘ c) (smoothPoint P A w 0) := by
  let := Surface.FiniteType.metric fin (Or.inl ⟨A.a⟩)
  let := cotangentGroup (fin.image A.a)
  let := cotangentSpace (fin.image A.a)
  intro e pair
  obtain ⟨D,e₀,d,ds,_,full⟩ := smooth_tangent fin A w fe' sol' c hc
  have eq : e = e₀ := by
    apply ContinuousLinearEquiv.ext
    funext y
    obtain ⟨v,rfl⟩ := onto y
    apply ContinuousLinearMap.coe_injective
    apply complex_dual_ext
    intro q
    change (e (L v) q).re = (e₀ (L v) q).re
    rw [pair,dL.hasFDerivAt.unique ds.hasFDerivAt]
    exact (full v.val q).symm
  subst e
  rw [smooth_origin P A w base',← Surface.FiniteType.sphere_origin P A]
  let p := Surface.FiniteType.sphereProjection P A
  refine metricChart_of_sphere (fin.image A.a) p (e₀ ∘ c) (e₀.toContinuousLinearMap.comp D)
    (e₀.toContinuousLinearMap.hasStrictFDerivAt.comp 0 d) full ?_
    (relative_upper fin A) (relative_lift fin A)
  obtain ⟨U,op,m,inj⟩ := hc.1.isLocallyInjective (p 0)
  exact ⟨U,op.mem_nhds m,e₀.injective.comp_injOn inj⟩

/-- Compatibility theorem with the former bundled axiom 34. Its exact
statement is preserved, but it is now a theorem. -/
theorem smooth_infinitesimal_duality_combined
    (fe : E.Finite) (base : (w 0).val = Homeomorph.refl Y)
    (sol : ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val) :
    letI := Surface.FiniteType.metric fin (Or.inl ⟨A.a⟩)
    ContinuousAt (smoothPoint P A w) 0 ∧
      Teichmuller.Deformation.Infinitesimal (smoothPoint P A w) (fun q : Q (A.a '' P) => dhNorm q)
        (fun q v => 2 * test q v.val 1) := by
  let := Surface.FiniteType.metric fin (Or.inl ⟨A.a⟩)
  have sphere : Nonempty (S ≃ₜ Y) := ⟨A.a⟩
  obtain ⟨c,hc,hn⟩ := Teichmuller.normalized_moduli_local_homeomorphism fin sphere
    (sphere_markings_surjective P sphere)
  have coord : Surface.FiniteType.NormalizedModuliCoordinates fin (Or.inl ⟨A.a⟩) c := ⟨hc,hn⟩
  obtain ⟨L,dL,onto⟩ := Teichmuller.smooth_deformation_submersion fin A w fe base sol c coord
  let := cotangentGroup (fin.image A.a)
  let := cotangentSpace (fin.image A.a)
  obtain ⟨e,pair⟩ := Teichmuller.infinitesimal_teichmuller_cotangent_pairing fin A w fe base sol c coord L dL onto
  have met := Teichmuller.teichmuller_finsler_metric_comparison fin A w fe base sol c coord L dL onto e pair
  let V := Q (A.a '' P) →L[ℂ] ℂ
  let : FiniteDimensional ℂ V := e.toLinearEquiv.finiteDimensional
  refine ⟨Beltrami.smooth_projection_continuous fin A w sol, V, inferInstance, inferInstance, inferInstance,
    e ∘ c, e.toContinuousLinearMap.comp L, met, ?_, ?_, ?_⟩
  · exact e.toContinuousLinearMap.hasStrictFDerivAt.comp 0 dL
  · exact e.surjective.comp onto
  · intro v b hb
    change ‖e (L v)‖ ≤ b ↔ ∀ q, 2 * test q v.val 1 ≤ b * dhNorm q
    simpa only [pair v] using dual_norm_iff (fin.image A.a) (e (L v)) b hb

end SplitInputs

/-- The original statement, with the original argument order. -/
theorem External.smooth_infinitesimal_duality {S : Type}
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
    {P : Set S} (fin : P.Finite) (A : Frame S) {E : Set Y} (fe : E.Finite)
    (w : smoothFields E → SphereMarking Y) (base : (w 0).val = Homeomorph.refl Y)
    (sol : ∀ᶠ v in 𝓝 0, Solves v.val (w v).val ∧ Normalized (w v).val) :
    letI := Surface.FiniteType.metric fin (Or.inl ⟨A.a⟩)
    ContinuousAt (smoothPoint P A w) 0 ∧
      Teichmuller.Deformation.Infinitesimal (smoothPoint P A w) (fun q : Q (A.a '' P) => dhNorm q)
        (fun q v => 2 * test q v.val 1) :=
  smooth_infinitesimal_duality_combined fin A w (fe := fe) (base := base) (sol := sol)

end Surface
end
