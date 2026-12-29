/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FlatGlue
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
open Surface Surface.FiniteType
/-! # Holomorphic continuation of an affine identification of one leaf

Use a common coordinate on the surface. The real line through the base
point supplies an accumulation set for the identity theorem.
-/

open Set Filter Topology Complex
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X}

private theorem chart_germ (C : Cylinder P) (e : Coordinate X) (z : ℂ)
    (hz : z ∈ strip C.h) (he : C.g z ∈ e.val.source) :
    AnalyticAt ℂ (e.val ∘ C.g) z ∧
      ∀ᶠ w in 𝓝 z, w ∈ strip C.h ∧ C.g w ∈ e.val.source := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have op : IsOpen (strip C.h) := isOpen_lt continuous_im.abs continuous_const
  have g := C.hol.mdifferentiableAt (op.mem_nhds hz)
  have near : ∀ᶠ w in 𝓝 z, w ∈ strip C.h ∧ C.g w ∈ e.val.source :=
    inter_mem (op.mem_nhds hz) (g.continuousAt (e.val.open_source.mem_nhds he))
  refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_, near⟩
  filter_upwards [near] with w hw
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hw.2).comp w
      (C.hol.mdifferentiableAt (op.mem_nhds hw.1)))

/-- An affine identification on one horizontal leaf determines a straight
coordinate change near each point of that leaf. -/
theorem _root_.Surface.FiniteType.Cylinder.local_of_line (B A : Cylinder P) (y : ℝ) (hy : |y| < B.h/2)
    {s : ℝ} {t : ℂ} (pos : 0 < |s|) (scale : |s| * B.c = A.c)
    (line : ∀ x : ℝ, (s : ℂ) * (x+y*I) + t ∈ strip A.h ∧
      B.g (x+y*I) = A.g ((s : ℂ) * (x+y*I) + t))
    (x : ℝ) : B.LocalStraight A (x+y*I) := by
  let z : ℂ := x+y*I
  let f : ℂ → ℂ := fun w => (s : ℂ) * w + t
  let e : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
  have hb : B.g z ∈ e.val.source := mem_chart_source _ _
  have ha : A.g (f z) ∈ e.val.source := (line x).2 ▸ hb
  obtain ⟨b,nb⟩ := chart_germ B e z (by simp [z,strip,hy]) hb
  obtain ⟨a,na⟩ := chart_germ A e (f z) (line x).1 ha
  have an : AnalyticAt ℂ f z := (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have tend : Tendsto (fun u : ℝ => (u : ℂ) + y * I) (𝓝[≠] x) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((continuous_ofReal.add continuous_const).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun eq => hu (ofReal_injective (add_right_cancel eq))
  have agree : ∀ᶠ w in 𝓝 z, e.val (B.g w) = e.val (A.g (f w)) := by
    apply (b.frequently_eq_iff_eventually_eq (a.comp an)).mp
    exact tend.frequently (Eventually.of_forall fun u => congrArg e.val (line u).2).frequently
  refine ⟨s,t,pos,scale,?_⟩
  filter_upwards [nb, an.continuousAt.eventually na, agree] with w bw aw eq
  exact ⟨aw.1,e.val.injOn bw.2 aw.2 eq⟩

end RiemannSurface.Flat
end
