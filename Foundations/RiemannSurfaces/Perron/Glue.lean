/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.CollaredGreen
public import Foundations.RiemannSurfaces.Perron.Green
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] {i : X → Y} {B : Set Y}

/-- Coordinate identification of the open exterior in the uncut surface. -/
structure Filling (C : Cut i B) (Z : Type*) [TopologicalSpace Z] [ChartedSpace ℂ Z] where
  e : OpenPartialHomeomorph Z ℂ
  he : e ∈ atlas ℂ Z
  inc : closedBall 0 2 ⊆ e.target
  E : OpenPartialHomeomorph Z X
  src : E.source = (e.symm '' closedBall 0 1)ᶜ
  overlap : ∀ z ∈ ringD, E (e.symm z) = C.j.symm z
  analytic : ∀ k ∈ atlas ℂ Z, ∀ l ∈ atlas ℂ X, ∀ z ∈ k.target,
    k.symm z ∈ E.source → E (k.symm z) ∈ l.source → AnalyticAt ℂ (l ∘ E ∘ k.symm) z

def HarmonicOff (G : Z → ℝ) (p : Z) : Prop :=
  ∀ k ∈ atlas ℂ Z, ∀ z ∈ k.target, k.symm z ≠ p → HarmonicAt (G ∘ k.symm) z

variable {C : Cut i B}

lemma Filling.pull (A : Filling C Z) {u : X → ℝ} (d : Harmonic u)
    {k : OpenPartialHomeomorph Z ℂ} (hk : k ∈ atlas ℂ Z) {z : ℂ}
    (hz : z ∈ k.target) (m : k.symm z ∈ A.E.source) :
    HarmonicAt ((u ∘ A.E) ∘ k.symm) z := by
  let l := chartAt ℂ (A.E (k.symm z))
  have hl : l ∈ atlas ℂ X := chart_mem_atlas _ _
  have b : A.E (k.symm z) ∈ l.source := mem_chart_source _ _
  have a := A.analytic k hk l hl z hz m b
  have t := harmonic_pull l.open_target (d l hl) a (l.map_source b)
  apply (harmonicAt_congr_nhds _).mp t
  filter_upwards [((A.E.continuousAt m).comp (k.symm.continuousAt hz)).eventually
    (l.open_source.eventually_mem b)] with w hw
  exact congrArg u (l.left_inv hw)

variable [IsManifold 𝓘(ℂ) ω Z]

theorem Filling.glue (A : Filling C Z) {U : Y → ℝ} {g : ℂ → ℝ}
    (d : Harmonic (U ∘ i)) (b : ∀ y ∉ B, 0 < U y)
    (a : HarmonicOnNhd g (ball 0 2 \ {(0:ℂ)})) (p : ∀ z ∈ ball 0 2 \ {(0:ℂ)}, 0 < g z)
    (agree : EqOn (U ∘ C.γ) g ringK) :
    ∃ G : Z → ℝ, HarmonicOff G (A.e.symm 0) ∧ (∀ x ≠ A.e.symm 0, 0 < G x) ∧
      EqOn (G ∘ A.e.symm) g (ball 0 2) ∧ EqOn G (U ∘ i ∘ A.E) A.E.source := by
  let W := A.e.symm '' ball 0 2
  let G (x : Z) := if x ∈ W then g (A.e x) else U (i (A.E x))
  have sb := ball_subset_closedBall.trans A.inc
  have op : IsOpen W := A.e.symm.isOpen_image_of_subset_source isOpen_ball sb
  have inn (x) (h : x ∈ W) : G x = g (A.e x) := by simp [G,h]
  have out : EqOn G (U ∘ i ∘ A.E) A.E.source := by
    intro x hx
    by_cases h : x ∈ W
    · rw [inn _ h]
      obtain ⟨z,hz,rfl⟩ := h
      have m : z ∈ ringD := ⟨hz,fun t => (show A.e.symm z ∉ A.e.symm '' closedBall 0 1
        by rwa [← mem_compl_iff,← A.src]) ⟨z,t,rfl⟩⟩
      rw [A.e.right_inv (sb hz),← agree (ringSub m)]
      simp only [Function.comp_apply,C.chart m,A.overlap z m]
    simp [G,h]
  have inside (x) (hx : x ∈ W) (n : x ≠ A.e.symm 0) :
      A.e x ∈ ball 0 2 \ {(0:ℂ)} ∧ x ∈ A.e.source := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [A.e.right_inv (sb hz)]
    exact ⟨⟨hz,fun e => n (congrArg A.e.symm e)⟩,A.e.map_target (sb hz)⟩
  have outside (x) (hx : x ∉ W) : x ∈ A.E.source := by
    rw [A.src]
    exact fun h => hx (image_mono (closedBall_subset_ball (by norm_num : (1:ℝ) < 2)) h)
  refine ⟨G,?_,?_,?_,out⟩
  · intro k hk z hz n
    by_cases m : k.symm z ∈ W
    · have j := inside _ m n
      have t := harmonic_pull (isOpen_ball.sdiff isClosed_singleton) a
        (change_analytic A.he hk hz j.2) j.1
      apply (harmonicAt_congr_nhds _).mpr t
      filter_upwards [(k.symm.continuousAt hz) (op.mem_nhds m)] with w hw
      exact inn _ hw
    have t := A.pull d hk hz (outside _ m)
    apply (harmonicAt_congr_nhds _).mpr t
    filter_upwards [(k.symm.continuousAt hz) (A.E.open_source.mem_nhds (outside _ m))] with w hw
    exact out hw
  · intro x n
    by_cases m : x ∈ W
    · rw [inn _ m]
      exact p _ (inside _ m n).1
    rw [out (outside _ m)]
    apply b
    intro l
    have v : i (A.E x) ∈ (range i)ᶜ := by rw [C.boundary];exact Or.inl l
    exact v ⟨_,rfl⟩
  intro z hz
  exact (inn _ ⟨z,hz,rfl⟩).trans (congrArg g (A.e.right_inv (sb hz)))

theorem Filling.green [T2Space X] [T2Space Y] [CompactSpace Y] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ) ω X] (A : Filling C Z) (h : Border i) (p : Peaks i) :
    ∃ (G : Z → ℝ) (U : Y → ℝ) (v : ℂ → ℝ),
      HarmonicOff G (A.e.symm 0) ∧ (∀ x ≠ A.e.symm 0, 0 < G x) ∧
      Tendsto G (𝓝[≠] (A.e.symm 0)) atTop ∧ HarmonicOnNhd v (ball 0 2) ∧
      (∀ z ∈ ball (0:ℂ) 2, G (A.e.symm z) = v z - pole 0 z) ∧
      Continuous U ∧ (∀ y ∈ B, U y = 0) ∧ EqOn G (U ∘ i ∘ A.E) A.E.source := by
  obtain ⟨U,g,c,d,z,b,a,l,t,m,v,dv,e⟩ := C.green h p
  obtain ⟨G,u,q,j,r⟩ := A.glue d b a l m
  refine ⟨G,U,v,u,q,?_,dv,fun w hw => (j hw).trans (e w),c,z,r⟩
  have h0 : (0:ℂ) ∈ A.e.target := A.inc (mem_closedBall_self (by norm_num))
  have hs := A.e.map_target h0
  have f : Tendsto A.e (𝓝 (A.e.symm 0)) (𝓝 0) := by
    simpa only [A.e.right_inv h0] using (A.e.continuousAt hs).tendsto
  have n : Tendsto A.e (𝓝[≠] (A.e.symm 0)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨f.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (A.e.open_source.mem_nhds hs)] with w hw hw'
    exact fun a => hw (A.e.injOn hw' hs ((show A.e w = 0 from a).trans (A.e.right_inv h0).symm))
  apply (t.comp n).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (A.e.open_source.mem_nhds hs),
    mem_nhdsWithin_of_mem_nhds (f (ball_mem_nhds _ (by norm_num : (0:ℝ) < 2)))] with w hw hw'
  exact (j hw').symm.trans (congrArg G (A.e.left_inv hw))
