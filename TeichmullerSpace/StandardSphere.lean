/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Criterion

@[expose] public section
/-! # An oriented topological model and base points for punctured spheres -/
open Surface Filter Topology Set
open scoped Manifold
namespace Thurston.Sphere
noncomputable section

scoped instance countableBase : SecondCountableTopology Y :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ Y

def realChart (c : OpenPartialHomeomorph Y ℂ) : OpenPartialHomeomorph Y Plane :=
  c.trans frame.toHomeomorph.toOpenPartialHomeomorph

scoped instance realCharts : ChartedSpace Plane Y where
  atlas := realChart '' atlas ℂ Y
  chartAt x := realChart (chartAt ℂ x)
  mem_chart_source x := ⟨mem_chart_source ℂ x, trivial⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas ℂ x)

theorem sameOrientation {a b : OpenPartialHomeomorph Y ℂ}
    (ha : a ∈ atlas ℂ Y) (hb : b ∈ atlas ℂ Y) (x : Y)
    (ax : x ∈ a.source) (bx : x ∈ b.source) : SameOrientation x a b := by
  let u := a.symm.trans b
  let v := b.symm.trans a
  have hz : a x ∈ u.source :=
    ⟨a.map_source ax, show a.symm (a x) ∈ b.source by rwa [a.left_inv ax]⟩
  have h := analyticTransitions a b ha hb (a x) hz
  have d := (analyticTransitions b a hb ha (u (a x)) (u.map_source hz)).differentiableAt
  have he : v ∘ u =ᶠ[𝓝 (a x)] id := by
    filter_upwards [u.open_source.mem_nhds hz] with y hy using u.left_inv hy
  refine ((SameOrientation.of_inverse h d he).chart a ax rfl).congr .rfl ?_
  filter_upwards [a.open_source.mem_nhds ax] with y hy
  exact congrArg b (a.left_inv hy)

theorem oriented {b : OpenPartialHomeomorph Y ℂ} (hb : b ∈ atlas ℂ Y) : OrientedChart b := by
  apply (orientedChart_iff _).mpr
  rintro _ ⟨a, ha, rfl⟩ x ax bx
  refine (sameOrientation ha hb x ax.1 bx).congr ?_ .rfl
  exact Eventually.of_forall fun y => (frame.symm_apply_apply (a y)).symm

scoped instance orientation : OrientedSurface Y where
  compatible := by
    rintro a ha _ ⟨b, hb, rfl⟩
    exact oriented hb a ha

theorem positiveId : PositiveMarking (Homeomorph.refl Y) := by
  change OrientedChart ((Homeomorph.refl Y).toOpenPartialHomeomorph.trans south)
  apply (orientedChart_iff _).mpr
  intro a ha x ax hx
  have hs : south ∈ atlas ℂ Y := Or.inl rfl
  exact (orientedChart_iff south).mp (oriented hs) a ha x ax hx.2

/-- The standard Riemann sphere, with any prescribed marked set. -/
def basepoint (P : Set Y) : TeichmullerSpace Y P := TeichmullerSpace.mk (positiveId.marked P)

theorem nonempty (P : Set Y) : Nonempty (TeichmullerSpace Y P) := ⟨basepoint P⟩

@[simp] theorem forget_basepoint {P Q : Set Y} (sub : P ⊆ Q) :
    TeichmullerSpace.forget sub (basepoint Q) = basepoint P := rfl

theorem fixed_basepoint (F : ThurstonMap Y) (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F.f) :
    Function.IsFixedPt F.sigma (basepoint F.P) := by
  apply (F.sigma_graph _ _).mp
  exact ⟨positiveId.marked _, positiveId.marked _, rfl, rfl, Homeomorph.refl Y, F.f,
    ⟨ContinuousMap.HomotopyRel.refl (Homeomorph.refl Y).toContinuousMap F.P,
      fun _ => (Homeomorph.refl Y).isHomeomorph⟩, h,
      fun _ => rfl⟩

end
end Thurston.Sphere
