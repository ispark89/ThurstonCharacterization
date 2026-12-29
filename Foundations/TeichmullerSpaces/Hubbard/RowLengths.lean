/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BoxSpeed

@[expose] public section
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex Function
open Surface.Weyl RiemannSurface.Flat Quasiconformal.Rings
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g h : X ≃ₜ Z} {pos : 0 < K}
  {J : Set X} {W : Type} [MetricSpace W]

namespace ReturnBox
variable (R : ReturnBox q J)

def row (y : ℝ) (hy : y ∈ R.base) (s : unitInterval) : ↥(Pᶜ) :=
  ⟨R.f (xy (R.T * s.val) y),R.nat.avoids _ (R.domain y hy _ ⟨mul_nonneg R.length.le s.property.1,
    mul_le_of_le_one_right R.length.le s.property.2⟩)⟩

def rowPath (y : ℝ) (hy : y ∈ R.base) : Path (R.row y hy 0) (R.row y hy 1) where
  toFun := R.row y hy
  source' := rfl
  target' := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact R.nat.hol.continuousOn.comp_continuous (f := fun s : unitInterval => xy (R.T*s.val) y)
      (by unfold xy; fun_prop) (fun s => R.domain y hy _ ⟨mul_nonneg R.length.le s.property.1,
        mul_le_of_le_one_right R.length.le s.property.2⟩)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem row_loop (cyl : R.cylinder = true) (y : ℝ) (hy : y ∈ R.base) :
    R.row y hy 0 = R.row y hy 1 := by
  apply Subtype.ext
  simpa [row] using R.seam cyl y hy

end ReturnBox

/-- Shortest paths are compared on the punctured surface. A loop may
change its base point. For an open segment both endpoints are fixed. -/
def ShortestRows (q : QuadraticDifferential P) (F : C(↥(Pᶜ),W)) : Prop :=
  ∀ (J : Set X) (R : ReturnBox q J), InjOn R.f (flowBox R.T R.H) →
    ∀ (y : ℝ) (hy : y ∈ R.base),
    let p := R.rowPath y hy
    (R.cylinder = false → ∀ r : Path (F (R.row y hy 0)) (F (R.row y hy 1)),
      (p.map F.continuous).Homotopic r → ENNReal.ofReal R.T ≤ r.length) ∧
    (∀ hc : R.cylinder = true, ∀ (z : W) (r : Path z z) (s : Path (F (R.row y hy 0)) z),
      ((p.cast rfl (R.row_loop hc y hy)).map F.continuous).Homotopic
        ((s.trans r).trans s.symm) → ENNReal.ofReal R.T ≤ r.length)

variable {C : StretchAtlas (opposite q) h pos} {H : X → ℝ} {e : Z → W}
  [ConnectedSpace X] [SecondCountableTopology Z] [CompactSpace X] [CompactSpace Z]
  {G : C(↥(Pᶜ),W)}

theorem HorizontalSpeed.row_length (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (a : (opposite q).area univ = 1) (metric : ChartDistances C e)
    (repG : ∀ x : ↥(Pᶜ), G x = e (g x))
    (R : ReturnBox (opposite q) J) (inj : InjOn R.f (flowBox R.T R.H)) :
    ∀ᵐ y ∂volume.restrict (Ioo 0 R.H), ∀ hy : y ∈ R.base,
      IntegrableOn (fun t => H (R.f (xy t y))) (Ioo 0 R.T) →
      let d := ∫ t in Ioo 0 R.T, H (R.f (xy t y))
      0 ≤ d ∧ ((R.rowPath y hy).map G.continuous).length ≤ ENNReal.ofReal d := by
  filter_upwards [speed.row_upper b bs orient qc a metric R inj] with y up hy int
  have bound := up int
  let u := fun t => H (R.f (xy t y))
  let A := fun v => ∫ t in (0:ℝ)..v, u t
  have eq : A R.T - A 0 = ∫ t in Ioo 0 R.T, u t := by
    simp only [A,intervalIntegral.integral_same,sub_zero,
      intervalIntegral.integral_of_le R.length.le,integral_Ioc_eq_integral_Ioo]
  change 0 ≤ (∫ t in Ioo 0 R.T, u t) ∧ _ ≤ ENNReal.ofReal (∫ t in Ioo 0 R.T, u t)
  rw [← eq]
  refine ⟨dist_nonneg.trans (bound 0 R.T le_rfl R.length.le le_rfl),?_⟩
  apply path_upper _ R.length
  intro r s rs
  change dist (G (R.row y hy r)) (G (R.row y hy s)) ≤ _
  rw [repG,repG]
  exact bound _ _ (mul_nonneg R.length.le r.property.1)
    (mul_le_mul_of_nonneg_left rs R.length.le) (mul_le_of_le_one_right R.length.le s.property.2)

end Teichmuller.Hubbard
