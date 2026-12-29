/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.BeltramiCover

@[expose] public section
/-! # The dual of coefficient pullback in a rational square

The affine trace formula descends to L∞ equivalence classes because
the pullback of a planar null set is null. The same pullback operator
on the coefficient ball realizes the marked Thurston map.
-/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold

noncomputable section
namespace Surface
open SphereQuadratic

namespace Beltrami

/-- A measurable representative which obeys the essential norm bound everywhere. -/
theorem bounded_representative (μ : Coeff) :
    ∃ ν : ℂ → ℂ, TestField ν ∧ ⇑μ =ᵐ[volume] ν := by
  let s := {z : ℂ | ‖μ z‖ ≤ ‖μ‖}
  have ms : MeasurableSet s := measurableSet_le
    (Lp.stronglyMeasurable μ).measurable.norm measurable_const
  refine ⟨s.indicator μ, ⟨⟨‖μ‖, ?_⟩, (Lp.stronglyMeasurable μ).measurable.indicator ms⟩, ?_⟩
  · intro z
    by_cases hz : z ∈ s
    · rwa [Set.indicator_of_mem hz]
    rw [Set.indicator_of_notMem hz,norm_zero]
    exact norm_nonneg _
  · filter_upwards [ae_bound μ] with z hz
    exact (Set.indicator_of_mem (show z ∈ s from hz) _).symm

theorem test_congr {P : Set Y} (q : Q P) {μ ν : ℂ → ℂ} (e : μ =ᵐ[volume] ν) (k : ℂ) :
    test q μ k = test q ν k := by
  apply integral_congr_ae
  filter_upwards [e] with z hz
  rw [hz]

/-- The adjoint identity for every L∞ coefficient and every complex scalar. -/
theorem test_pull {R : Y → Y} {d : ℕ} (deg : RationalDegree R d)
    {P P' : Set Y} (hp : P.Finite) (hp' : P'.Finite) (q : Q P') (r : Q P)
    (push : Push R q r) (μ : Coeff) (k : ℂ) :
    test q (pull deg.1 deg.finite μ) k = test r μ k := by
  obtain ⟨ν,bounded,e⟩ := bounded_representative μ
  have pulled : ⇑(pull deg.1 deg.finite μ) =ᵐ[volume] beltramiPull R ν := by
    filter_upwards [pull_ae deg.1 deg.finite μ, (nonsingular deg.1 deg.finite).ae e]
      with z hz eq
    rw [hz,beltramiPull,beltramiPull,eq]
  rw [test_congr q pulled k, test_congr r e k]
  exact External.trace_change_variables deg hp hp' q r push ν bounded k

end Beltrami

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- Proposition 3.2 in coefficient coordinates. The test functionals are
well-defined on L∞ and include all coefficient directions, with no
marked-velocity or Cauchy transformation assumption. -/
theorem proposition_3_2 (F : ThurstonMap S) (A B : Frame S) (R : Y → Y)
    (sq : Square F A B R) (q : Q (B.a '' F.P)) :
    ∃! r : Q (A.a '' F.P), Push R q r ∧
      ∀ (μ : Beltrami.Coeff) (k : ℂ),
        test q (Beltrami.pull sq.1 sq.degree.finite μ) k = test r μ k := by
  have hp : (A.a '' F.P).Finite := F.pcf.image _
  have hp' : (B.a '' F.P).Finite := F.pcf.image _
  have marks : MapsTo R (B.a '' F.P) (A.a '' F.P) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, F.mapsTo_P hx, (sq.2 x).symm⟩
  have unram (y : Y) (off : R y ∉ A.a '' F.P) : ∃ U ∈ 𝓝 y, InjOn R U := by
    obtain ⟨x, rfl⟩ := B.a.surjective y
    exact sq.injective_sheet fun h => off ⟨_, criticalValue_mem h, (sq.2 x).symm⟩
  obtain ⟨r, hr⟩ := External.trace_regular sq.degree hp hp' marks unram q
  exact ⟨r, ⟨hr,Beltrami.test_pull sq.degree hp hp' q r hr⟩,
    fun _ hs => Push.unique hp hs.1 hr⟩

namespace Beltrami

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
  [OrientedSurface S] [CompactSpace S]

/-- Integrating a coefficient before pullback agrees with integrating its
linear pullback in the source marking, with the extra punctures forgotten. -/
theorem sigma_projection {F : ThurstonMap S} {A B : Frame S} {R : Y → Y}
    (sq : Square F A B R) (μ : Disk) :
    F.sigma (projection F ⟨A.a,A.pos⟩ μ) =
      projection F ⟨B.a,B.pos⟩ (pullDisk sq.1 sq.degree.finite μ) := by
  let ν := pullDisk sq.1 sq.degree.finite μ
  let U := deform ⟨A.a,A.pos⟩ μ
  let V := deform ⟨B.a,B.pos⟩ ν
  let T := (solution μ).val ∘ R ∘ (solution ν).val.symm
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T :=
    holomorphic_square sq.1 sq.degree.finite (μ := μ) (solves μ)
  have fin : (T ⁻¹' {∞}).Finite := by
    apply ((sq.degree.finite ((solution μ).val.symm ∞)).preimage
      (solution ν).val.symm.injective.injOn).subset
    intro z hz
    exact (solution μ).val.eq_symm_apply.mpr hz
  have square : Square F ⟨U.val,U.property⟩ ⟨V.val,V.property⟩ T := by
    refine ⟨rationalOnSphere_of_mdifferentiable hol fin, ?_⟩
    intro x
    change (solution μ).val (R ((solution ν).val.symm ((solution ν).val (B.a x)))) =
      (solution μ).val (A.a (F.f x))
    rw [Homeomorph.symm_apply_apply,sq.2]
  exact square.sigma

end Beltrami
end Surface
end
