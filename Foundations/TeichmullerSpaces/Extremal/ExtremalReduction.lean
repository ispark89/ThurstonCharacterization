/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.EmbeddedTransfer
public import Foundations.Quasiconformal.Rings.UnitRigidity

@[expose] public section
open HyperbolicSurface.Representatives Quasiconformal.Rings Surface Surface.FiniteType
/-! # Reduction of extremality to representative maps and sharp tests

The diagonal case holds on any compactification. On surfaces of negative
Euler characteristic, uniformization transfers embedded cylinders and
the analytic rigidity theorem handles distortion one. The remaining
inputs are the representatives and approximating curve classes.
-/
open Surface Thurston Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Extremal

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- The diagonal vanishes even if a height spectrum is empty or unbounded. -/
theorem heightDistance_self (x : TeichmullerSpace S P) : heightDistance x x = 0 := by
  unfold heightDistance
  have eq : insert (0:ℝ) {r : ℝ | ∃ C, Essential P C ∧
      r = Real.log (cylinderHeight x C true / cylinderHeight x C true) / 2} = {0} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_insert _ _))
    rintro r (h|⟨C,_,rfl⟩)
    · exact h
    by_cases hz : cylinderHeight x C true = 0
    · simp [hz]
    simp [div_self hz]
  rw [eq,csSup_singleton]

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]

private theorem in_atlas {e : X → Y} (de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    {a : OpenPartialHomeomorph X ℂ} {b : OpenPartialHomeomorph Y ℂ}
    (ha : a ∈ atlas ℂ X) (hb : b ∈ atlas ℂ Y) {p : X} (ap : p ∈ a.source)
    (bp : e p ∈ b.source) : AnalyticAt ℂ (b ∘ e ∘ a.symm) (a p) := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le (n := ω) le_top
  have ht : Tendsto a.symm (𝓝 (a p)) (𝓝 p) :=
    by simpa only [a.left_inv ap] using (a.continuousAt_symm (a.map_source ap)).tendsto
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [a.open_target.mem_nhds (a.map_source ap),
    ((de.continuous.continuousAt.tendsto.comp ht).eventually
      (b.open_source.eventually_mem bp))] with z hz h
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) hb h).comp z
      ((de _).comp z (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) ha hz)))

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
/-- A biholomorphic change of target preserves positive markings. -/
theorem marking_biholomorphic (f : S ≃ₜ X) (pos : IsOrientationPreservingMarking f)
    (e : X ≃ₜ Y) (de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (di : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) :
    IsOrientationPreservingMarking (f.trans e) := by
  apply (marking_iff _).mpr
  intro b hb
  apply (orientedChart_iff _).mpr
  intro k hk x hx bx
  let p := f x
  let a := chartAt ℂ p
  let c := f.toOpenPartialHomeomorph.trans a
  have ap : p ∈ a.source := mem_chart_source _ _
  have bp : e p ∈ b.source := bx.2
  have orient := (marking_iff f).mp pos a (chart_mem_atlas _ _)
  apply ((orientedChart_iff c).mp orient k hk x hx ⟨trivial,ap⟩).trans
  let u := b ∘ e ∘ a.symm
  let v := a ∘ e.symm ∘ b.symm
  have hu : AnalyticAt ℂ u (a p) := in_atlas de (chart_mem_atlas _ _) hb ap bp
  have hv : DifferentiableAt ℂ v (u (a p)) := by
    rw [show u (a p) = b (e p) by simp only [u, Function.comp_apply,a.left_inv ap]]
    exact (in_atlas di hb (chart_mem_atlas ℂ p) bp (by rwa [e.symm_apply_apply])).differentiableAt
  have he : v ∘ u =ᶠ[𝓝 (a p)] id := by
    have ht : Tendsto a.symm (𝓝 (a p)) (𝓝 p) :=
      by simpa only [a.left_inv ap] using (a.continuousAt_symm (a.map_source ap)).tendsto
    filter_upwards [a.open_target.mem_nhds (a.map_source ap),
      ((e.continuous.continuousAt.tendsto.comp ht).eventually
        (b.open_source.eventually_mem bp))] with z hz h
    change e (a.symm z) ∈ b.source at h
    simp only [u,v,Function.comp_apply,b.left_inv h,e.symm_apply_apply,a.right_inv hz,id]
  refine ((SameOrientation.of_inverse hu hv he).chart c (q := x) ⟨trivial,ap⟩ rfl).congr .rfl ?_
  filter_upwards [c.open_source.mem_nhds (show x ∈ c.source from ⟨trivial,ap⟩)] with y hy
  change b (e (a.symm (a (f y)))) = b (e (f y))
  rw [a.left_inv (show f y ∈ a.source from hy.2)]

end

variable {M N : MarkedRiemannSurface S P}

theorem represents_of_equivalent (h : TeichEquivalent M N) : RepresentsQC M N 1 := by
  let := M.topology
  let := M.charted
  let := M.analytic
  let := N.topology
  let := N.charted
  let := N.analytic
  obtain ⟨e,de,di,iso⟩ := h
  refine ⟨e,⟨le_rfl,?_⟩,marking_biholomorphic M.f M.orientation e de di,iso⟩
  intro A
  obtain ⟨B,eq,m⟩ := patch_cylinder de.mdifferentiableOn e.injective.injOn A (subset_univ _)
  exact ⟨B,eq,by rw [m,div_one],by rw [m,one_mul]⟩

/-- At equivalent markings any admissible distortion is at least one,
while a biholomorphic representative attains that bound in either direction. -/
theorem extremal_of_equivalent (h : TeichEquivalent M N) : HeightExtremalPair M N := by
  unfold HeightExtremalPair
  dsimp only
  rw [TeichmullerSpace.mk_eq_mk.mpr h,heightDistance_self,mul_zero,Real.exp_zero]
  exact ⟨fun _ _ qc _ => qc.1,represents_of_equivalent h,represents_of_equivalent h.symm,
    fun _ => h⟩

theorem extremal_negative_of_tests [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Negative S P)
    (M N : MarkedRiemannSurface S P) {L : ℝ}
    (f : RepresentsQC M N L) (r : RepresentsQC N M L) (w : HeightWitness M N L) :
    HeightExtremalPair M N :=
  extremal_of_tests (height_transfer_negative fin neg M N) f r
    (fun e => RepresentsQC.rigid (e ▸ f)) w

end Teichmuller.Extremal
end
