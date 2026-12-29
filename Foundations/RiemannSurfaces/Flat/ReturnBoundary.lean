/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FirstReturn

@[expose] public section
/-! # Intrinsic boundary geometry of a returning disk

Identify the horizontal and vertical boundary germs in every lifted
natural coordinate. Although the projection of the lifted arc need not
be globally injective, compactness and injectivity of the lifted arc let
us restrict the computation to one germ at a time.
-/
open Complex Set Filter Topology Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P}
  [TopologicalSpace Y] [T2Space Y] {π : Y → X}
  {D : Set ℂ} {F : ℂ → Y}

omit [T2Space X] in
/-- An embedded compact vertical segment remains vertical when seen
in any other natural-coordinate germ. -/
theorem NaturalDevelopment.lifted_vertical_aligned
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D) (cF : ContinuousOn F D)
    {x a b : ℝ} (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (inj : InjOn (F ∘ verticalPoint x) (Icc a b))
    {E : Set ℂ} {g : ℂ → Y} (oe : IsOpen E) (cg : ContinuousOn g E)
    (ng : NaturalDevelopment q E (π ∘ g)) {z : ℂ} (hz : z ∈ E) :
    ∀ᶠ w in 𝓝 z, g w ∈ (F ∘ verticalPoint x) '' Icc a b → w.re = z.re := by
  let γ := F ∘ verticalPoint x
  have cγ : ContinuousOn γ (Icc a b) := cF.comp (verticalPoint_continuous x).continuousOn seg
  have c := cg.continuousAt (oe.mem_nhds hz)
  by_cases hit : g z ∈ γ '' Icc a b
  · obtain ⟨t,ht,eq⟩ := hit
    let p := verticalPoint x t
    obtain ⟨s,ss,ev⟩ := ng.match_germs nf oe od hz (seg _ ht) (congrArg π eq.symm)
    let τ := fun w : ℂ => p+s*(w-z)
    have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have tz : τ z = p := by simp [τ]
    obtain ⟨U,uo,pu,_,iu⟩ := nf.locally_injective q od (seg _ ht)
    have near : ∀ᶠ w in 𝓝 z, τ w ∈ U := ct.continuousAt (uo.mem_nhds (by rw [tz]; exact pu))
    let K := Icc a b ∩ (verticalPoint x ⁻¹' U)ᶜ
    have kc : IsCompact K := isCompact_Icc.inter_right (uo.preimage (verticalPoint_continuous x)).isClosed_compl
    have miss : g z ∉ γ '' K := by
      rintro ⟨v,hv,h⟩
      have vt : v = t := inj hv.1 ht (h.trans eq.symm)
      exact hv.2 (vt.symm ▸ pu : verticalPoint x v ∈ U)
    have tmp : IsClosed (γ '' K) := (kc.image_of_continuousOn (cγ.mono inter_subset_left)).isClosed
    filter_upwards [near,ev,c (tmp.isOpen_compl.mem_nhds miss)] with w hw he hm hit'
    obtain ⟨v,hv,vg⟩ := hit'
    have vm : verticalPoint x v ∈ U := by
      by_contra h
      exact hm ⟨v,⟨hv,h⟩,vg⟩
    have tv : τ w = verticalPoint x v := iu hw vm (he.symm.trans (congrArg π vg.symm))
    have rr := congrArg Complex.re tv
    rcases sq_eq_one_iff.mp ss with h|h <;> simp [τ,p,h] at rr <;> linarith
  · have cl : IsClosed (γ '' Icc a b) := (isCompact_Icc.image_of_continuousOn cγ).isClosed
    filter_upwards [c (cl.isOpen_compl.mem_nhds hit)] with w hw hit'
    exact (hw hit').elim

omit [T2Space Y] [T2Space X] in
/-- A closed subset over the core is horizontal in any lifted natural
chart. This includes each individual proper lift of a cylinder core. -/
theorem NaturalDevelopment.lifted_horizontal_aligned
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D) (cF : ContinuousOn F D)
    (A : Cylinder P) (hA : q.horizontal A) {L : Set Y} (cl : IsClosed L)
    (axis : L ⊆ π ⁻¹' A.core) {z : ℂ} (hz : z ∈ D) :
    ∀ᶠ w in 𝓝 z, F w ∈ L → w.im = z.im := by
  by_cases hit : F z ∈ L
  · filter_upwards [nf.core_preimage_germ od A hA hz (axis hit)] with w hw wh
    exact hw.mp (axis wh)
  · have c := cF.continuousAt (od.mem_nhds hz)
    filter_upwards [c (cl.isOpen_compl.mem_nhds hit)] with w hw wh
    exact (hw wh).elim

omit [T2Space X] in
/-- Every boundary germ of a lifted return disk is rectilinear. -/
theorem NaturalDevelopment.return_boundary_aligned
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D) (cF : ContinuousOn F D)
    (A : Cylinder P) (hA : q.horizontal A) {L : Set Y} (cl : IsClosed L)
    (axis : L ⊆ π ⁻¹' A.core)
    {x a b : ℝ} (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (inj : InjOn (F ∘ verticalPoint x) (Icc a b))
    {B : Set Y} (bd : frontier B ⊆ (F ∘ verticalPoint x) '' Icc a b ∪ L) :
    ∀ {E : Set ℂ} {g : ℂ → Y}, IsOpen E → ContinuousOn g E →
      NaturalDevelopment q E (π ∘ g) → ∀ z ∈ E, ∀ᶠ w in 𝓝 z,
      g w ∈ frontier B → w.re = z.re ∨ w.im = z.im := by
  intro E g oe cg ng z hz
  filter_upwards [nf.lifted_vertical_aligned od cF seg inj oe cg ng hz,
    ng.lifted_horizontal_aligned oe cg A hA cl axis hz] with w v h hw
  exact (bd hw).imp v h

omit [T2Space Y] [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Neither side nor either corner of a lifted return disk can
project to a zero or a marked point. -/
theorem NaturalDevelopment.return_boundary_regular
    (nf : NaturalDevelopment q D (π ∘ F))
    (A : Cylinder P) (hA : q.horizontal A) {L : Set Y} (axis : L ⊆ π ⁻¹' A.core)
    {x a b : ℝ} (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    {B : Set Y} (bd : frontier B ⊆ (F ∘ verticalPoint x) '' Icc a b ∪ L) :
    ∀ y ∈ frontier B, π y ∉ singularSet q := by
  have ng : NaturalDevelopment q (strip A.h) A.g := ⟨A.hol,A.avoids,hA⟩
  intro y hy
  rcases bd hy with ⟨t,ht,rfl⟩|hl
  · exact nf.avoids_singularSet (seg t ht)
  · obtain ⟨r,hr⟩ := (show π y ∈ A.core from axis hl)
    rw [← hr]
    exact ng.avoids_singularSet (show (r:ℂ) ∈ strip A.h by simp [strip,A.hpos])

end RiemannSurface.Flat
