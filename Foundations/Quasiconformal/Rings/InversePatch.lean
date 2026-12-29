/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.RingPatch
public import Foundations.RiemannSurfaces.Cylinders.StripInverse
public import Foundations.Quasiconformal.Tensor.PreferredBounds

@[expose] public section
open RiemannSurface.Cylinders Surface Surface.FiniteType
/-! # Reversing local coordinates without assuming inverse ring bounds

The forward map in inverse coordinates uses the holomorphic inverse of a
univalent parameter. Each cylinder in this patch can therefore be tested
by the original forward ring condition on the surface.
-/

open Surface Thurston Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Rings

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- The inverse of an injective holomorphic parameter is a positive
holomorphic coordinate on its open image. -/
theorem parameter_inverse {D : Set ℂ} (op : IsOpen D) {p : ℂ → Z}
    (dp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) (ip : InjOn p D) :
    IsOpen (p '' D) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (invFunOn p D) (p '' D) ∧
      ∀ z ∈ p '' D, SameOrientation z (chartAt ℂ z) (invFunOn p D) := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  have germ (y : ℂ) (hy : y ∈ D) : p '' D ∈ 𝓝 (p y) ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invFunOn p D) (p y) ∧
      SameOrientation (p y) (chartAt ℂ (p y)) (invFunOn p D) := by
    let a := chartAt ℂ (p y)
    have ay : p y ∈ a.source := mem_chart_source _ _
    obtain ⟨w,eq,_,hw⟩ := local_strip_inverse op hy dp ip
    have dw : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w (a (p y)) :=
      mdifferentiableAt_iff_differentiableAt.mpr hw.self_of_nhds.1
    have da := (mdifferentiable_chart (I := 𝓘(ℂ)) (p y)).mdifferentiableAt ay
    have tw : Tendsto (w ∘ a) (𝓝 (p y)) (𝓝 y) := by
      have lim := (dw.comp (p y) da).continuousAt.tendsto
      rwa [Function.comp_apply,show w (a (p y)) = y from eq] at lim
    have cp := dp.continuousOn.continuousAt (op.mem_nhds hy)
    have near : ∀ᶠ z in 𝓝 (p y), w (a z) ∈ D ∧ p (w (a z)) = z := by
      filter_upwards [tw (op.mem_nhds hy), a.open_source.mem_nhds ay,
        (cp.tendsto.comp tw) (a.open_source.mem_nhds ay),
        (a.continuousAt ay).eventually hw] with z hz az pw h
      exact ⟨hz,a.injOn pw az h.2⟩
    have eqw : invFunOn p D =ᶠ[𝓝 (p y)] w ∘ a := by
      filter_upwards [near] with z hz
      exact (congrArg (invFunOn p D) hz.2.symm).trans (ip.leftInvOn_invFunOn hz.1)
    refine ⟨near.mono (fun z hz => ⟨w (a z),hz⟩),(dw.comp (p y) da).congr_of_eventuallyEq eqw,?_⟩
    have an : AnalyticAt ℂ w (a (p y)) :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr (hw.mono fun _ h => h.1)
    have diff : DifferentiableAt ℂ (a ∘ p) (w (a (p y))) := by
      rw [show w (a (p y)) = y from eq]
      exact mdifferentiableAt_iff_differentiableAt.mp (da.comp y (dp.mdifferentiableAt (op.mem_nhds hy)))
    have ie : (a ∘ p) ∘ w =ᶠ[𝓝 (a (p y))] id := hw.mono fun _ h => h.2
    exact ((SameOrientation.of_inverse an diff ie).chart a ay rfl).congr .rfl eqw.symm
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (germ y hy).1
  · rintro _ ⟨y,hy,rfl⟩
    exact (germ y hy).2.1.mdifferentiableWithinAt
  · rintro _ ⟨y,hy,rfl⟩
    exact (germ y hy).2.2

/-- In a source chart and a univalent target parameter the forward map
satisfies the ring bound, is the inverse coordinate change, and has
nonnegative Jacobian. -/
theorem inverse_patch {X Z : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] {g : X ≃ₜ Z} {K : ℝ}
    (q : RingQC K g) {D : Set ℂ} (op : IsOpen D) {p : ℂ → Z}
    (dp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) (ip : InjOn p D) (x : X)
    {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] (b : S ≃ₜ X)
    (pos : IsOrientationPreservingMarking b) (orient : IsOrientationPreservingMarking (b.trans g)) :
    let V := D ∩ (g.symm ∘ p) ⁻¹' (chartAt ℂ x).source
    let f := chartAt ℂ x ∘ g.symm ∘ p
    ∃ (U : Set ℂ) (u : ℂ → ℂ), IsOpen U ∧ ContinuousOn u U ∧ InjOn u U ∧
      RingOn K U u ∧ u '' U = V ∧ LeftInvOn f u U ∧
        (∀ᵐ z : ℂ, z ∈ U → 0 ≤ Weyl.jac (fderiv ℝ u z)) := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let a := chartAt ℂ x
  let w := g ∘ a.symm
  let U := a.target ∩ w ⁻¹' (p '' D)
  let u := invFunOn p D ∘ w
  obtain ⟨openP,di,ori⟩ := parameter_inverse op dp ip
  have cw : ContinuousOn w a.target := g.continuous.comp_continuousOn a.symm.continuousOn
  have ou : IsOpen U := cw.isOpen_inter_preimage a.open_target openP
  have maps : MapsTo w U (p '' D) := fun _ h => h.2
  have iw : InjOn w U := g.injective.comp_injOn (a.symm.injOn.mono inter_subset_left)
  have cu : ContinuousOn u U := di.continuousOn.comp (cw.mono inter_subset_left) maps
  have iu : InjOn u U := (invFunOn_injOn_image p D).comp iw maps
  have right {z : ℂ} (hz : z ∈ U) : u z ∈ D ∧ p (u z) = g (a.symm z) := invFunOn_pos (maps hz)
  refine ⟨U,u,ou,cu,iu,⟨q.1,?_⟩,?_,?_,?_⟩
  · intro A sub
    have da : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a.symm a.target :=
      (mdifferentiable_chart (I := 𝓘(ℂ)) x).2
    obtain ⟨B,rb,mb⟩ := patch_cylinder da a.symm.injOn A (sub.trans inter_subset_left)
    obtain ⟨C,rc,lo,hi⟩ := q.2 B
    have inc : C.region ⊆ p '' D := by
      rw [rc,rb,image_image]
      exact (maps.mono_left sub).image_subset
    obtain ⟨E,re,me⟩ := patch_cylinder di (invFunOn_injOn_image p D) C inc
    rw [mb] at lo hi
    refine ⟨E,?_,me.symm ▸ lo,me.symm ▸ hi⟩
    rw [re,rc,rb,image_image,image_image]
    rfl
  · ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(right hz).1,?_⟩
      change g.symm (p (u z)) ∈ a.source
      rw [(right hz).2,g.symm_apply_apply]
      exact a.map_target hz.1
    · rintro ⟨hy,ha⟩
      change g.symm (p y) ∈ a.source at ha
      let z := a (g.symm (p y))
      have wz : w z = p y := (congrArg g (a.left_inv ha)).trans (g.apply_symm_apply _)
      refine ⟨z,⟨a.map_source ha,show w z ∈ p '' D by rw [wz]; exact ⟨y,hy,rfl⟩⟩,?_⟩
      exact (congrArg (invFunOn p D) wz).trans (ip.leftInvOn_invFunOn hy)
  · intro z hz
    change a (g.symm (p (u z))) = z
    rw [(right hz).2,g.symm_apply_apply,a.right_inv hz.1]
  · refine Eventually.of_forall fun z hz => ?_
    apply (Weyl.orientation_jac ((ou.eventually_mem hz).mono
      fun _ h => cu.continuousAt (ou.mem_nhds h))).2
    let d := chartAt ℂ (w z)
    let s := b.symm (a.symm z)
    have left : b s = a.symm z := b.apply_symm_apply _
    have first : SameOrientation z id (d ∘ w) := by
      have ba := (marking_iff _).mp pos a (chart_mem_atlas _ _)
      have bg := (marking_iff _).mp orient d (chart_mem_atlas _ _)
      have e := oriented_change (x := s) ba bg
        ⟨trivial,show b s ∈ a.source by rw [left]; exact a.map_target hz.1⟩
        ⟨trivial,show g (b s) ∈ d.source by rw [left]; exact mem_chart_source _ _⟩
      change SameOrientation (a (b s)) id (fun t => d (g (b (b.symm (a.symm t))))) at e
      simp only [left,a.right_inv hz.1,Homeomorph.apply_symm_apply] at e
      exact e
    apply first.trans
    refine (ori (w z) (maps hz)).precomp (f := w) rfl ?_ ?_
    · exact (ou.eventually_mem hz).mono fun _ h => cw.continuousAt (a.open_target.mem_nhds h.1)
    · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ou.mem_nhds hz)] with y ne hy
      exact fun eq => ne (iw hy hz eq)

end Quasiconformal.Rings
end
