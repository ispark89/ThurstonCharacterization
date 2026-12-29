/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.ReturnGeometry
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
/-! # Lifting a regular return to a covering plane

The quadratic differential and its coefficients stay downstairs. On the
cover we test regularity by pulling back their local unit identity via
the projection. This avoids any global integrability assumption on the
pullback to an infinite-sheeted cover.
-/
open Surface Surface.FiniteType Set Topology Filter Function
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Equality on an open domain preserves the analytic unit identity. -/
theorem NaturalDevelopment.congr_open {D : Set ℂ} {f g : ℂ → X}
    (nd : NaturalDevelopment q D f) (od : IsOpen D) (eq : EqOn g f D) :
    NaturalDevelopment q D g := by
  have ev (z : ℂ) (hz : z ∈ D) : g =ᶠ[𝓝 z] f :=
    (show ∀ᶠ w in 𝓝 z, w ∈ D from od.mem_nhds hz).mono (fun _ hw => eq hw)
  constructor
  · intro z hz
    exact ((nd.hol.mdifferentiableAt (od.mem_nhds hz)).congr_of_eventuallyEq (ev z hz)).mdifferentiableWithinAt
  · intro z hz
    rw [eq hz]
    exact nd.avoids z hz
  · intro z hz e he
    have ev' : e.val ∘ g =ᶠ[𝓝 z] e.val ∘ f := (ev z hz).mono (fun _ h => congrArg e.val h)
    rw [eq hz,ev'.deriv_eq]
    exact nd.unit z hz e (eq hz ▸ he)

/-- A vertical segment in an arbitrary open domain has an open convex
neighborhood in that domain. -/
theorem vertical_convex_neighborhood {D : Set ℂ} (od : IsOpen D) {x a b : ℝ}
    (seg : ∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ D) :
    ∃ W : Set ℂ, IsOpen W ∧ Convex ℝ W ∧ W ⊆ D ∧
      ∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ W := by
  let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*Complex.I
  let K := z '' Icc a b
  have kc : IsCompact K := isCompact_Icc.image
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have cv : Convex ℝ K := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ r s hr hs eq
    refine ⟨r • u + s • v, (convex_Icc a b) hu hv hr hs eq, ?_⟩
    simp only [smul_eq_mul,z,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
    have sum : (r:ℂ)+(s:ℂ)=1 := by exact_mod_cast eq
    linear_combination -(x:ℂ)*sum
  have sub : K ⊆ D := image_subset_iff.mpr (fun t ht => seg t ht)
  obtain ⟨δ,dp,inside⟩ := kc.exists_thickening_subset_open od sub
  exact ⟨Metric.thickening δ K, Metric.isOpen_thickening,cv.thickening δ,inside,
    fun t ht => Metric.self_subset_thickening dp K (mem_image_of_mem z ht)⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Lift a regular natural development to an arbitrary covering plane
of the punctured surface on a whole neighborhood of a compact vertical
segment. One may prescribe the initial sheet. -/
theorem NaturalDevelopment.lift_vertical {D : Set ℂ} {f : ℂ → X}
    (nd : NaturalDevelopment q D f) (od : IsOpen D)
    {π : ℂ → ↥(Pᶜ : Set X)} (cov : IsCoveringMap π)
    {x a b : ℝ} (ab : a ≤ b)
    (seg : ∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ D)
    {c : ℂ} (start : (π c).val = f ((x:ℂ)+(a:ℂ)*Complex.I)) :
    ∃ (W : Set ℂ) (F : ℂ → ℂ), IsOpen W ∧ Convex ℝ W ∧ W ⊆ D ∧
      (∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ W) ∧
      F ((x:ℂ)+(a:ℂ)*Complex.I) = c ∧ ContinuousOn F W ∧
      EqOn (Subtype.val ∘ π ∘ F) f W ∧
      NaturalDevelopment q W (Subtype.val ∘ π ∘ F) := by
  classical
  obtain ⟨W,wo,wc,wd,sw⟩ := vertical_convex_neighborhood od seg
  let z₀ : W := ⟨_,sw a ⟨le_rfl,ab⟩⟩
  let : ContractibleSpace W := wc.contractibleSpace ⟨_,z₀.property⟩
  let := wo.locallyPathConnectedSpace
  let g : C(W, ↥(Pᶜ : Set X)) :=
    ⟨fun z => ⟨f z,nd.avoids z (wd z.property)⟩,
      (nd.hol.continuousOn.mono wd).domRestrict.subtype_mk _⟩
  obtain ⟨G,⟨st,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts g z₀ c (Subtype.ext start)
  let F : ℂ → ℂ := fun z => if hz : z ∈ W then G ⟨z,hz⟩ else 0
  have eq (z : ℂ) (hz : z ∈ W) : F z = G ⟨z,hz⟩ := dite_eq_left hz
  have cf : ContinuousOn F W := continuousOn_iff_continuous_domRestrict.mpr
    (G.continuous.congr (fun z => (eq z z.property).symm))
  have lift : EqOn (Subtype.val ∘ π ∘ F) f W := by
    intro z hz
    change (π (F z)).val = f z
    rw [eq z hz]
    exact congrArg Subtype.val (congrFun pr ⟨z,hz⟩)
  exact ⟨W,F,wo,wc,wd,sw,(eq _ z₀.property).trans st,cf,lift,
    (nd.mono wd).congr_open wo lift⟩

/-- No lifted vertical return to a specified subset of the plane.
Only open convex parameter domains are tested. The natural coordinate
condition is local along the projection to X. -/
def NoPlanarVerticalReturn (q : QuadraticDifferential P) (π : ℂ → X)
    (L : Set ℂ) : Prop :=
  ∀ (W : Set ℂ) (F : ℂ → ℂ), IsOpen W → Convex ℝ W → ContinuousOn F W →
    NaturalDevelopment q W (π ∘ F) → ∀ (x a b : ℝ), a < b →
    (∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ W) →
    F ((x:ℂ)+(a:ℂ)*Complex.I) ∈ L → F ((x:ℂ)+(b:ℂ)*Complex.I) ∉ L

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- The quotient return problem is equivalent to the planar problem
when the full preimage of the core is L. Surjectivity is needed only
above the core. -/
theorem noVerticalReturn_iff_planar (A : Cylinder P)
    {π : ℂ → ↥(Pᶜ : Set X)} (cov : IsCoveringMap π) {L : Set ℂ}
    (above : A.core ⊆ range (Subtype.val ∘ π))
    (line : (Subtype.val ∘ π) ⁻¹' A.core = L) :
    NoVerticalReturn q A ↔ NoPlanarVerticalReturn q (Subtype.val ∘ π) L := by
  subst L
  constructor
  · intro nr W F ow _ _ nf x a b ab seg
    exact nr W (Subtype.val ∘ π ∘ F) ow nf x a b ab seg
  · intro nr D f od nd x a b ab seg ha hb
    obtain ⟨c,st⟩ := above ha
    obtain ⟨W,F,ow,cv,_,sw,_,cf,eq,nf⟩ := nd.lift_vertical od cov ab.le seg st
    have liftCore (t : ℝ) (ht : t ∈ Icc a b) :
        F ((x:ℂ)+(t:ℂ)*Complex.I) ∈ (Subtype.val ∘ π) ⁻¹' A.core ↔
          f ((x:ℂ)+(t:ℂ)*Complex.I) ∈ A.core := by
      change (Subtype.val ∘ π ∘ F) _ ∈ A.core ↔ _
      rw [eq (sw t ht)]
    exact nr W F ow cv cf nf x a b ab sw
      ((liftCore a ⟨le_rfl,ab.le⟩).mpr ha) ((liftCore b ⟨ab.le,le_rfl⟩).mpr hb)

omit [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] in
/-- A covering projection followed by inclusion of a subspace of the
surface is locally injective and continuous. -/
theorem planeProjection_local {U : Set X} {π : ℂ → U} (cov : IsCoveringMap π) (y : ℂ) :
    ContinuousAt (Subtype.val ∘ π) y ∧ ∃ U ∈ 𝓝 y, InjOn (Subtype.val ∘ π) U := by
  obtain ⟨U,op,hy,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective y
  exact ⟨(continuous_subtypeVal.comp cov.continuous).continuousAt,
    U,op.mem_nhds hy,fun _ hu _ hv e => inj hu hv (Subtype.ext e)⟩

end RiemannSurface.Flat
