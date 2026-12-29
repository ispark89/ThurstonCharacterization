/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.JacobianSign

@[expose] public section
/-! # Sign of an embedding into a Riemann surface

The local orientation test agrees in all holomorphic coordinates.
Its constancy on a connected source therefore controls the sign of the
Jacobian even when the image requires more than one chart. -/

open Thurston Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Surface.Weyl

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

private theorem chart_orientation {x y z : Z} (ax : x ∈ (chartAt ℂ y).source)
    (bx : x ∈ (chartAt ℂ z).source) :
    SameOrientation x (chartAt ℂ y) (chartAt ℂ z) := by
  let a := chartAt ℂ y
  let b := chartAt ℂ z
  let u := a.symm.trans b
  let v := b.symm.trans a
  have hz : a x ∈ u.source :=
    ⟨a.map_source ax, show a.symm (a x) ∈ b.source by rwa [a.left_inv ax]⟩
  have h : AnalyticAt ℂ u (a x) :=
    analyticInCharts (f := id) (p := y) (q := z) (x := x) mdifferentiable_id ax bx
  have d : DifferentiableAt ℂ v (u (a x)) := by
    rw [show u (a x) = b x from congrArg b (a.left_inv ax)]
    exact (analyticInCharts (f := id) (p := z) (q := y) (x := x)
      mdifferentiable_id bx ax).differentiableAt
  have he : v ∘ u =ᶠ[𝓝 (a x)] id := by
    filter_upwards [u.open_source.mem_nhds hz] with w hw using u.left_inv hw
  refine ((SameOrientation.of_inverse h d he).chart a ax rfl).congr .rfl ?_
  filter_upwards [a.open_source.mem_nhds ax] with w hw
  exact congrArg b (a.left_inv hw)

/-- A continuous embedding of a connected plane domain into a Riemann
surface has a single weak Jacobian sign in every target chart. -/
theorem surface_sign {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] {D : Set ℂ} {p : ℂ → Z} (op : IsOpen D)
    (conn : IsPreconnected D) (cp : ContinuousOn p D) (inj : InjOn p D)
    (og : ∀ (y : Z) {s : Set ℂ}, IsOpen s → s ⊆ D → MapsTo p s (chartAt ℂ y).source →
      IsOpen ((chartAt ℂ y ∘ p) '' s)) :
    (∀ y : Z, ∀ z ∈ D, p z ∈ (chartAt ℂ y).source →
      0 ≤ jac (fderiv ℝ (chartAt ℂ y ∘ p) z)) ∨
    (∀ y : Z, ∀ z ∈ D, p z ∈ (chartAt ℂ y).source →
      jac (fderiv ℝ (chartAt ℂ y ∘ p) z) ≤ 0) := by
  let F := fun y : Z => chartAt ℂ y ∘ p
  let U := fun y : Z => D ∩ p ⁻¹' (chartAt ℂ y).source
  let P := fun z : ℂ => SameOrientation z id (F (p z))
  have ou (y : Z) : IsOpen (U y) :=
    cp.isOpen_inter_preimage op (chartAt ℂ y).open_source
  have cu (y : Z) : ContinuousOn (F y) (U y) :=
    (chartAt ℂ y).continuousOn.comp (cp.mono inter_subset_left) (fun _ h => h.2)
  have cont (y : Z) {z : ℂ} (hz : z ∈ U y) : ∀ᶠ w in 𝓝 z, ContinuousAt (F y) w :=
    ((ou y).eventually_mem hz).mono fun _ hw => (cu y).continuousAt ((ou y).mem_nhds hw)
  have cmp (y : Z) {z : ℂ} (hz : z ∈ U y) : P z ↔ SameOrientation z id (F y) := by
    have h : SameOrientation z (F (p z)) (F y) := by
      refine (chart_orientation (mem_chart_source ℂ (p z)) hz.2).precomp rfl ?_ ?_
      · exact (op.eventually_mem hz.1).mono fun _ hw => cp.continuousAt (op.mem_nhds hw)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (op.mem_nhds hz.1)]
          with w hw hd
        exact fun e => hw (inj hd hz.1 e)
    exact ⟨fun t => t.trans h, fun t => t.trans h.symm⟩
  have loc (z : ℂ) (hz : z ∈ D) : ∀ᶠ w in 𝓝 z, P z ↔ P w := by
    let y := p z
    have zu : z ∈ U y := ⟨hz, mem_chart_source ℂ (p z)⟩
    have iu : InjOn (F y) (U y) :=
      (chartAt ℂ y).injOn.comp (inj.mono inter_subset_left) (fun _ h => h.2)
    have h := orientation_local (ou y) (cu y) iu
      (fun os sub => og y os (sub.trans inter_subset_left) (fun _ hs => (sub hs).2)) zu
    filter_upwards [h, (ou y).eventually_mem zu] with w hw wu
    exact (cmp y zu).trans (hw.trans (cmp y wu).symm)
  by_cases h : ∃ z ∈ D, P z
  · obtain ⟨x,hx,px⟩ := h
    left
    intro y z hz hy
    have c : P x ↔ P z :=
      conn.induction₂ (fun u v => P u ↔ P v)
        (fun u hu => (loc u hu).filter_mono nhdsWithin_le_nhds)
        (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hz
    exact (orientation_jac (cont y ⟨hz,hy⟩)).2 ((cmp y ⟨hz,hy⟩).mp (c.mp px))
  · right
    intro y z hz hy
    exact le_of_not_gt fun hp =>
      h ⟨z,hz,(cmp y ⟨hz,hy⟩).mpr ((orientation_jac (cont y ⟨hz,hy⟩)).1 hp)⟩

end Surface.Weyl
end
