/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.AnalyticLift
public import TeichmullerSpace.Isotopy

@[expose] public section

/-! # Uniqueness of the pulled-back marked surface over a fixed target -/
open Surface Topology Filter Set
open scoped Manifold ContDiff
namespace Thurston

section Charts
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]

theorem inCharts {f : X → Y} {x p : X} {q : Y}
    (hx : x ∈ (chartAt ℂ p).source) (hy : f x ∈ (chartAt ℂ q).source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x ↔ ContinuousAt f x ∧
    DifferentiableAt ℂ (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) := by
  simpa only [mfld_simps, differentiableWithinAt_univ] using
    (mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (f := f) hx hy)

theorem analyticInCharts {f : X → Y} {x p : X} {q : Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hx : x ∈ (chartAt ℂ p).source) (hy : f x ∈ (chartAt ℂ q).source) :
    AnalyticAt ℂ (chartAt ℂ q ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) := by
  let a := chartAt ℂ p
  let b := chartAt ℂ q
  have hs : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by simpa only [a.left_inv hx] using (a.continuousAt_symm (a.map_source hx)).tendsto
  apply analyticAt_of_eventually_diff
  filter_upwards [a.open_target.mem_nhds (a.map_source hx),
    ((hf x).continuousAt.tendsto.comp hs).eventually (b.open_source.mem_nhds hy)]
    with z hz h
  have d := ((inCharts (f := f) (p := p) (q := q) (a.map_target hz) h).mp (hf _)).2
  rwa [show chartAt ℂ p (a.symm z) = z from a.right_inv hz] at d

/-- A homeomorphism between two finite holomorphic covers over the same base
is holomorphic, including over branch values. -/
theorem mdiff_of_lift [T1Space X] {f : X → Z} {g : Y → Z}
    (h : X ≃ₜ Y) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (comm : ∀ x, g (h x) = f x)
    (fin : ∀ z, (f ⁻¹' {z}).Finite) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  intro x
  let a := chartAt ℂ x
  let b := chartAt ℂ (h x)
  let c := chartAt ℂ (f x)
  let H := b ∘ h ∘ a.symm
  let G := c ∘ g ∘ b.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : h x ∈ b.source := mem_chart_source _ _
  have cx : f x ∈ c.source := mem_chart_source _ _
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    simpa only [a.left_inv ax] using (a.continuousAt_symm (a.map_source ax)).tendsto
  have bh : ∀ᶠ z in 𝓝 (a x), h (a.symm z) ∈ b.source :=
    (h.continuous.continuousAt.tendsto.comp ht).eventually (b.open_source.mem_nhds bx)
  have hx : H (a x) = b (h x) := by simp only [H, Function.comp_apply, a.left_inv ax]
  have he : G ∘ H =ᶠ[𝓝 (a x)] c ∘ f ∘ a.symm := by
    filter_upwards [bh] with z hz
    simp only [H, G, Function.comp_apply, b.left_inv hz, comm]
  refine (inCharts (f := h) (p := x) (q := h x) ax bx).mpr
    ⟨h.continuous.continuousAt, (analyticAt_lift (h := H) (g := G) (x := a x) ?_ ?_ ?_ ?_).differentiableAt⟩
  · filter_upwards [bh, a.open_target.mem_nhds (a.map_source ax)] with z hz ha
    exact ContinuousAt.comp (f := h ∘ a.symm) (b.continuousAt hz) (ContinuousAt.comp (f := a.symm) h.continuous.continuousAt (a.continuousAt_symm ha))
  · rw [hx]
    exact analyticInCharts (p := h x) (q := f x) hg bx (by rw [comm]; exact cx)
  · exact (analyticInCharts (p := x) (q := f x) hf ax cx).congr he.symm
  · have away : (f ⁻¹' {f x} \ {x})ᶜ ∈ 𝓝 x :=
      (fin (f x)).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (a.open_target.mem_nhds (a.map_source ax)),
      nhdsWithin_le_nhds (ht away),
      nhdsWithin_le_nhds (((hf x).continuousAt.tendsto.comp ht) (c.open_source.mem_nhds cx))]
      with z hz ez ha hs hc
    intro eq
    have e : c (f (a.symm z)) = c (f x) := by
      change (c ∘ f ∘ a.symm) z = _
      rw [← ez, Function.comp_apply, eq]
      simpa only [Function.comp_apply, a.left_inv ax] using he.self_of_nhds
    apply hs
    refine ⟨c.injOn hc cx e, fun hh => hz ?_⟩
    exact (a.right_inv ha).symm.trans (congrArg a (show a.symm z = x from hh))

end Charts

private theorem finite_fiber_transfer {S X Y : Type} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Y] {f : S → S} (fin : ∀ z, (f ⁻¹' {z}).Finite)
    (a : S ≃ₜ Y) (b : S ≃ₜ X) {g : X → Y} (comm : ∀ x, g (b x) = a (f x)) (z : Y) :
    (g ⁻¹' {z}).Finite := by
  apply ((fin (a.symm z)).image b).subset
  intro y hy
  obtain ⟨x, rfl⟩ := b.surjective y
  exact ⟨x, a.injective ((comm x).symm.trans
    ((show g (b x) = z from hy).trans (a.apply_symm_apply z).symm)), rfl⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {f : S → S} {M N L : MarkedRiemannSurface S P}

/-- Two holomorphic presentations of the same finite-to-one map over the
same marked target give the same point of Teichmüller space. -/
theorem PullbackPair.uniqueSource (fin : ∀ z, (f ⁻¹' {z}).Finite)
    (p : PullbackPair f M N) (q : PullbackPair f M L) : TeichEquivalent N L := by
  let := M.topology
  let := N.topology
  let := L.topology
  let := M.charted
  let := N.charted
  let := L.charted
  let := N.hausdorff
  let := L.hausdorff
  let := M.analytic
  let := N.analytic
  let := L.analytic
  obtain ⟨b, g, hb, hg, eg⟩ := p
  obtain ⟨c, k, hc, hk, ek⟩ := q
  let h := b.symm.trans c
  have eh (x : S) : h (b x) = c x := by
    change c (b.symm (b x)) = c x
    rw [b.symm_apply_apply]
  have comm (y : N.X) : k (h y) = g y := by
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [eh, ek, eg]
  have rev (z : L.X) : g (h.symm z) = k z := by rw [← comm, h.apply_symm_apply]
  refine ⟨h, mdiff_of_lift h hg hk comm (finite_fiber_transfer fin M.f b eg),
    mdiff_of_lift h.symm hk hg rev (finite_fiber_transfer fin M.f c ek), ?_⟩
  have post := hb.postcomp h
  have e : h.toContinuousMap.comp b.toContinuousMap = c.toContinuousMap := by
    ext x
    exact eh x
  rw [e] at post
  obtain ⟨I, hi⟩ := post
  exact SurfaceIsotopicRel.trans ⟨I.symm, fun t => hi (unitInterval.symm t)⟩ hc

/-- Unconditional single-valuedness, independent of existence. -/
theorem ThurstonMap.singleValued [CompactSpace S] (F : ThurstonMap S)
    {τ υ w : TeichmullerSpace S F.P} (h : PullbackRel F.f τ υ)
    (k : PullbackRel F.f τ w) : υ = w := by
  obtain ⟨A, B, hA, hB, p⟩ := h
  obtain ⟨C, E, hC, hE, q⟩ := k
  have eq : TeichEquivalent C A := TeichmullerSpace.mk_eq_mk.mp (hC.trans hA.symm)
  have eq' := PullbackPair.uniqueSource F.fiber_finite (p.changeTarget eq F.liftsIsotopies) q
  exact hB.symm.trans ((TeichmullerSpace.mk_eq_mk.mpr eq').trans hE)

end Thurston
