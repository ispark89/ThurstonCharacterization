/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.GenusZero
public import Foundations.TeichmullerSpaces.Gardiner.TeichmullerExistence
public import Foundations.SurfaceTopology.Orientation
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
/-! # Quadratic differentials on the unmarked sphere

Preserve the auxiliary Liouville proof and the alternative derivation
from Teichmüller existence. Neither is needed for the genus-zero
uniformization theorem used by Douady–Hubbard.
-/
open Surface Thurston Thurston.Sphere Filter Topology Set
open scoped Manifold ContDiff Thurston.Sphere OnePoint
namespace Surface
noncomputable section
namespace SphereUniformization
private abbrev sc : Surface.FiniteType.Coordinate Y := ⟨south, Or.inl rfl⟩
private abbrev nc : Surface.FiniteType.Coordinate Y := ⟨north, by change north ∈ ({south, north} : Set _); simp⟩

/-- A global holomorphic quadratic differential on the unmarked Riemann sphere vanishes.
The reciprocal coordinate gives decay of the entire coefficient at infinity;
Liouville then gives zero, and the overlap law and continuity finish the proof. -/
theorem coeff_zero (q : Surface.FiniteType.QuadraticDifferential (∅ : Set Y)) :
    ∀ e z, q.coeff e z = 0 := by
  have an (e : Surface.FiniteType.Coordinate Y) (z : ℂ) : AnalyticAt ℂ (q.coeff e) z := by
    apply q.analytic
    · rcases e.property with ha | ha
      · change e.val = south at ha
        rw [ha]
        exact mem_univ _
      · change e.val = north at ha
        rw [ha]
        exact mem_univ _
    · simp
  have eq (z : ℂ) (hz : z ≠ 0) :
      q.coeff sc z = q.coeff nc z⁻¹ * (-(z^2)⁻¹)^2 := by
    have h := q.overlap sc nc (z : Y) (by rw [south_source]; exact OnePoint.coe_ne_infty _)
      (by change (z : Y) ≠ ((0 : ℂ) : Y); exact fun H => hz (OnePoint.coe_injective H)) (by simp)
    change q.coeff sc (south ↑z) =
      q.coeff nc (north ↑z) * deriv (north ∘ south.symm) (south ↑z)^2 at h
    rw [show (north ∘ south.symm) = (fun w : ℂ => w⁻¹) by funext w; rfl,
      south_coe, north_coe, deriv_inv] at h
    exact h
  have invlim : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have prodlim : Tendsto (fun z : ℂ => q.coeff nc z⁻¹ * (-(z^2)⁻¹)^2)
      (cocompact ℂ) (𝓝 0) := by
    have hh := ((an nc 0).continuousAt.tendsto.comp invlim).mul ((invlim.pow 2).neg.pow 2)
    simpa only [Function.comp_apply, inv_pow, ne_eq, zero_pow (by decide : 2 ≠ 0),
      neg_zero, mul_zero] using hh
  have southlim : Tendsto (q.coeff sc) (cocompact ℂ) (𝓝 0) := by
    apply prodlim.congr'
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact (eq z hz).symm
  have sz : q.coeff sc = 0 :=
    (show Differentiable ℂ (q.coeff sc) from fun z => (an sc z).differentiableAt).eq_const_of_tendsto_cocompact southlim
  have nz (z : ℂ) (hz : z ≠ 0) : q.coeff nc z = 0 := by
    have h := eq z⁻¹ (inv_ne_zero hz)
    rw [sz, Pi.zero_apply, inv_inv, zero_eq_mul] at h
    exact h.resolve_right (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (inv_ne_zero hz)))))
  have nz0 : q.coeff nc 0 = 0 := by
    have closed : IsClosed {z : ℂ | q.coeff nc z = 0} :=
      isClosed_eq (continuous_iff_continuousAt.mpr fun z => (an nc z).continuousAt) continuous_const
    have h : ({0} : Set ℂ)ᶜ ⊆ {z : ℂ | q.coeff nc z = 0} := fun z hz => nz z hz
    have hh := closure_minimal h closed
    rw [closure_compl_singleton] at hh
    exact hh (mem_univ _)
  intro e z
  rcases e.property with h | h
  · have he : e = sc := Subtype.ext h
    rw [he, sz]; rfl
  · have he : e = nc := Subtype.ext h
    rw [he]; by_cases hz : z = 0
    · rwa [hz]
    · exact nz z hz

/-- In particular no such differential has unit area. -/
theorem area_zero {P : Set Y} (hp : P = ∅) (q : Surface.FiniteType.QuadraticDifferential P) : q.area univ = 0 := by
  subst P
  unfold Surface.FiniteType.QuadraticDifferential.area
  have h : {a : ℝ | ∃ (n : ℕ) (e : Fin n → Surface.FiniteType.Coordinate Y) (s : Fin n → Set ℂ),
      (∀ i, MeasurableSet (s i) ∧ s i ⊆ (e i).val.target ∧ (e i).val.symm '' s i ⊆ univ) ∧
      (∀ i j, i ≠ j → Disjoint ((e i).val.symm '' s i) ((e j).val.symm '' s j)) ∧
      a = ∑ i, ∫ z in s i, ‖q.coeff (e i) z‖} = {0} := by
    ext a
    constructor
    · rintro ⟨n,e,s,_,_,rfl⟩
      simp [coeff_zero q]
    · rintro (rfl : a = 0)
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  rw [h, csSup_singleton]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [SecondCountableTopology X]
  [ConnectedSpace X] [CompactSpace X]
attribute [local instance] realCharts orientation
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

/-- Apply Teichmüller existence from the standard sphere to the given surface.
The nonconformal branch is impossible because its source differential has unit area. -/
theorem uniform (sphere : Nonempty (X ≃ₜ Y)) :
    ∃ e : X ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  obtain ⟨a, ha⟩ := External.positive_marking (S := X) (inferInstance : OrientedSurface X) sphere
  let M := ha.marked (∅ : Set X)
  let N : MarkedRiemannSurface X ∅ :=
    { X := X, f := Homeomorph.refl X, orientation := id_marking }
  obtain ⟨K,h,H⟩ := Teichmuller.Gardiner.existence_sphere (P := ∅) finite_empty (Or.inl sphere) M N
  rcases H.2.2.2.2 with ⟨_,hd,hi⟩ | ⟨_,q,μ,hq,_,_⟩
  · exact ⟨h.symm, hi, hd⟩
  · exfalso
    have hP : M.f '' (∅ : Set X) = ∅ := image_empty _
    have hz : q.area univ = 0 := area_zero hP q
    linarith
end SphereUniformization
end
end Surface
