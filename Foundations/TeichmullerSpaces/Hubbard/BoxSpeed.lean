/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.RationalRows
public import Foundations.TeichmullerSpaces.Hubbard.MeasuredPieces
public import Foundations.TeichmullerSpaces.Hubbard.MetricRows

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

/-- The distance in the target metric is bounded by the Euclidean chord
on a sufficiently small natural chart. Distances at marked points are
irrelevant, so e can also represent a metric on the punctured target. -/
def ChartDistances (C : StretchAtlas q h pos) (e : Z → W) : Prop :=
  ContinuousOn e (h '' singularSet q)ᶜ ∧
  ∀ z ∉ h '' singularSet q, ∃ (i : ℕ) (V : Set Z), V ∈ 𝓝 z ∧ V ⊆ C.g i '' C.E i ∧
    ∀ u ∈ C.E i, C.g i u ∈ V → ∀ v ∈ C.E i, C.g i v ∈ V →
      dist (e (C.g i u)) (e (C.g i v)) ≤ ‖v-u‖

def RegularRow (g : X ≃ₜ Z) (h : X ≃ₜ Z) (R : ReturnBox q J) (y : ℝ) : Prop :=
  ∀ t ∈ Icc 0 R.T, g (R.f (xy t y)) ∉ h '' singularSet q

variable [CompactSpace X] [ConnectedSpace X]

omit [ChartedSpace ℂ Z] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem regular_rows (a : q.area univ = 1) (R : ReturnBox q J) (g h : X ≃ₜ Z) :
    ∀ᵐ y ∂volume.restrict (Ioo 0 R.H), RegularRow g h R y := by
  have fin := (singularSet_finite (coefficient_nonzero_of_area a)).image h
  have cnt := countable_inverse R.op R.nat (fin.preimage g.injective.injOn).countable
  have null := (cnt.image Complex.im).measure_zero (volume : Measure ℝ)
  have ae : ∀ᵐ y : ℝ, y ∉ Complex.im '' (R.D ∩ R.f ⁻¹' (g ⁻¹' (h '' singularSet q))) := ae_iff.mpr (measure_mono_null (fun _ m => not_not.mp m) null)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ae] with y hy out t ht hit
  have yb : y ∈ R.base := by rwa [R.interval]
  exact out ⟨xy t y,⟨R.domain y yb t ht,hit⟩,by simp [xy]⟩

variable [SecondCountableTopology Z] [CompactSpace Z]
  {C : StretchAtlas (opposite q) h pos} {H : X → ℝ} {e : Z → W}

theorem HorizontalSpeed.row_upper (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (a : (opposite q).area univ = 1) (metric : ChartDistances C e)
    (R : ReturnBox (opposite q) J) (inj : InjOn R.f (flowBox R.T R.H)) :
    ∀ᵐ y ∂volume.restrict (Ioo 0 R.H),
      IntegrableOn (fun t => H (R.f (xy t y))) (Ioo 0 R.T) →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ R.T →
        dist (e (g (R.f (xy u y)))) (e (g (R.f (xy v y)))) ≤
          (∫ t in (0:ℝ)..v, H (R.f (xy t y))) - ∫ t in (0:ℝ)..u, H (R.f (xy t y)) := by
  have rows := speed.rational_rows b bs orient qc (flowBox_open _ _) (R.nat.mono R.domain_sub) inj
  filter_upwards [ae_restrict_of_ae rows,regular_rows a R g h,ae_restrict_mem measurableSet_Ioo]
    with y est reg hy int u v hu uv hv
  let k := fun t : ℝ => g (R.f (xy t y))
  have yb : y ∈ R.base := by rwa [R.interval]
  have ck : ContinuousOn k (Icc 0 R.T) :=
    g.continuous.comp_continuousOn (R.nat.hol.continuousOn.comp
      (show Continuous (fun t => xy t y) by unfold xy; fun_prop).continuousOn (R.domain y yb))
  apply row_dist_bound R.length (metric.1.comp ck (show MapsTo k (Icc 0 R.T)
    (h '' singularSet (opposite q))ᶜ from reg)) int _ hu uv hv
  intro x hx
  obtain ⟨i,V,vn,vs,short⟩ := metric.2 _ (reg x hx)
  obtain ⟨ε,ep,ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (show ∀ᶠ t in 𝓝[Icc 0 R.T] x, k t ∈ V from ck x hx vn))
  refine ⟨ε,ep,?_⟩
  intro r s r0 rs st xr sx
  have le : (r:ℝ) ≤ s := by exact_mod_cast rs.le
  have hit (t : ℝ) (ht : t ∈ Icc (r:ℝ) (s:ℝ)) : k t ∈ V :=
    ball (y := t) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
      ⟨r0.le.trans ht.1,ht.2.trans st.le⟩
  have left := hit _ (left_mem_Icc.mpr le)
  have right := hit _ (right_mem_Icc.mpr le)
  obtain ⟨mr,er⟩ := C.pull_spec i (g := g) (f := R.f) (z := xy r y) (vs left)
  obtain ⟨ms,es⟩ := C.pull_spec i (g := g) (f := R.f) (z := xy s y) (vs right)
  have d := short _ mr (er.symm ▸ left) _ ms (es.symm ▸ right)
  rw [er,es] at d
  apply d.trans (est i r s rs ?_)
  intro t ht
  have m : t ∈ Ioo 0 R.T := ⟨r0.trans_le ht.1,ht.2.trans_lt st⟩
  exact ⟨by simpa [xy,flowBox] using And.intro m hy,vs (hit t ht)⟩
end Teichmuller.Hubbard
