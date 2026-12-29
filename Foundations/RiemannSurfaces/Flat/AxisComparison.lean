/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.MetricGeometry.Axis
public import Foundations.RiemannSurfaces.Flat.PathLength

@[expose] public section
/-! # Reduction of flat area comparison to a metric axis

This lemma records exactly the metric input still needed for the general
flat-surface comparison: a global isometric axis of the appropriate deck
action, together with the length comparison for the lifted test paths.
It does not furnish these hypotheses for a singular flat surface.
-/
open Complex Surface Surface.FiniteType Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace RiemannSurface.Flat

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [hX : IsManifold 𝓘(ℂ) ω X]
  {P : Set X} {Z : Type*} [MetricSpace Z]
include hX

/-- A metric-axis comparison for the horizontal test paths, including
equality of the pullback coefficient and local minimality of each lifted
test path in the area equality case. There is no assumption of inclusion
of the test cylinder in a reference cylinder. -/
theorem area_of_metric_axis (hp : P.Finite) (q : QuadraticDifferential P)
    (B : Cylinder P) {c : ℝ} (hc : 0 < c)
    (T : Z → Z) (hT : Isometry T) (a : ℝ → Z) (ha : Isometry a)
    (step : ∀ t, T (a t) = a (t+c))
    (lift : ℝ → ℝ → Z)
    (ends : ∀ y, |y| < B.h/2 → lift y B.c = T (lift y 0))
    (length : ∀ y, |y| < B.h/2 →
      arcLength (lift y) 0 B.c ≤ ENNReal.ofReal (pathLength q (fun x : ℝ => B.g (x+y*I)) 0 B.c)) :
    B.modulus*c^2 ≤ q.area B.region ∧
    (q.area B.region = B.modulus*c^2 →
      (∃ k : ℂ, ‖k‖ = (c/B.c)^2 ∧
        ∀ z ∈ strip B.h, stripCoefficient q B z = k) ∧
      ∀ y, |y| < B.h/2 → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ B.c →
        arcLength (lift y) u v = edist (lift y u) (lift y v)) := by
  have lo (y : ℝ) (hy : |y| < B.h/2) :
      c ≤ pathLength q (fun x : ℝ => B.g (x+y*I)) 0 B.c := by
    have bd := (MetricGeometry.axis_curve_length T hT a ha hc.le step B.cpos.le (ends y hy)).trans
      (length y hy)
    by_contra! h
    have lt : ENNReal.ofReal (pathLength q (fun x : ℝ => B.g (x+y*I)) 0 B.c) <
        ENNReal.ofReal c := (ENNReal.ofReal_lt_ofReal_iff hc).mpr h
    exact (not_lt_of_ge bd) lt
  have cmp := constant_coefficient_of_length_bound hp q B hc
    (fun ρ pos dens y hy _ => by
      rw [← cylinder_path_length q B ρ pos dens y hy]
      exact lo y hy)
  refine ⟨cmp.1,fun eq => ?_⟩
  obtain ⟨k,kn,coeff⟩ := cmp.2 eq
  refine ⟨⟨k,kn,coeff⟩,?_⟩
  obtain ⟨ρ,_,pos,dens,_,_⟩ := flat_area (.charts X) hp q B
  intro y hy
  have speed (x : ℝ) : ρ (x+y*I) = c/B.c := by
    let z : ℂ := x+y*I
    have hz : z ∈ strip B.h := by simp [z,strip,hy]
    let e : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
    have he : B.g z ∈ e.val.source := mem_chart_source _ _
    have norm := congrArg (fun w : ℂ => ‖w‖) ((stripCoefficient_eq q B e hz he).symm.trans (coeff z hz))
    rw [norm_mul,norm_pow,kn] at norm
    have sq := (dens z hz e he).trans norm
    exact (sq_eq_sq₀ (pos z) (div_nonneg hc.le B.cpos.le)).mp sq
  have len : pathLength q (fun x : ℝ => B.g (x+y*I)) 0 B.c = c := by
    rw [cylinder_path_length q B ρ pos dens y hy]
    simp_rw [speed]
    rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left B.cpos.le,smul_eq_mul]
    field_simp [B.cpos.ne']
  have sh : arcLength (lift y) 0 B.c = ENNReal.ofReal c := by
    refine le_antisymm ?_ (MetricGeometry.axis_curve_length T hT a ha hc.le step B.cpos.le (ends y hy))
    simpa only [len] using length y hy
  exact MetricGeometry.axis_curve_equality T hT a ha hc.le step (ends y hy) sh

end RiemannSurface.Flat
end
