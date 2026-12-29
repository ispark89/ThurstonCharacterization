/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FanPullback

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat RiemannSurface.Flat.ConeFan
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [CompactSpace X] [ConnectedSpace X] {K : ℝ} {P : Set X} {q : QuadraticDifferential P}

open Fan
/-- The finite sector fan induces a locally convex midpoint rule. On
each regular flat chart its germ is the affine midpoint and the distance
is the horizontal/vertical maximum with the prescribed stretch. -/
theorem zero_mid (nz : ∃ x, x ∉ q.zeroLocus) (kp : 0 < K) {p : X} (hp : p ∉ P) :
    ∃ (d : X → X → ℝ) (m : X → X → X) (U : Set X), U ∈ 𝓝 p ∧ LocalMid d m U ∧
      ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
      (0:ℂ) ∈ D → f 0 ∈ U → f 0 ≠ p → ∃ V ∈ 𝓝 (0:ℂ), ∀ u ∈ V, ∀ v ∈ V,
      d (f u) (f v) = max |(u-v).re| (1/K*|(u-v).im|) ∧ m (f u) (f v) = f ((u+v)/2) := by
  obtain ⟨L⟩ := localFan_of_germs q (nonzero_germ_of_nonzero nz) hp
  let r := L.R / 4
  have rp : 0 < r := by unfold r; linarith [L.positive]
  have lt : 2*r < L.R := by unfold r; linarith [L.positive]
  obtain ⟨d,m,U,un,lm,small,inner,back⟩ := pullback L kp rp lt
  refine ⟨d,m,interior U,interior_mem_nhds.mpr un,lm.mono interior_subset,?_⟩
  intro D f op nf h0 inside ne
  have hu := interior_subset inside
  have loc := flat_chart L kp lt op nf h0 ne (interior_subset (small hu))
  have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds h0)
  have fn := ct (isOpen_interior.mem_nhds inside)
  have tn : Tendsto (fun z : ℂ × ℂ => (z.1+z.2)/2) (𝓝 ((0,0):ℂ × ℂ)) (𝓝 (0:ℂ)) := by
    simpa using (show Continuous (fun z : ℂ × ℂ => (z.1+z.2)/2) by fun_prop).tendsto (0,0)
  have ev := loc.and (tn.eventually (show ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ interior U from fn))
  rw [Filter.Eventually,nhds_prod_eq] at ev
  obtain ⟨A,na,B,nb,sub⟩ := mem_prod_iff.mp ev
  refine ⟨A ∩ B ∩ f ⁻¹' interior U,inter_mem (inter_mem na nb) fn,?_⟩
  intro u h v k
  obtain ⟨⟨dist_eq,mid_eq⟩,hm⟩ := sub (a := (u,v)) ⟨h.1.1,k.1.2⟩
  obtain ⟨e,g,mh⟩ := back _ (interior_subset h.2) _ (interior_subset k.2)
  exact ⟨e.trans dist_eq,(cone_bij L kp lt).injOn mh
    (interior_subset (inner (interior_subset hm))) (g.trans mid_eq)⟩
end Teichmuller.Hubbard
