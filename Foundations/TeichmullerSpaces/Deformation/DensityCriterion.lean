/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.SphereLimit
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19

@[expose] public section
open Surface Surface.FiniteType
/-! # Density and exact extremality at a limiting quadratic direction -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere ComplexConjugate
noncomputable section
namespace Teichmuller.Deformation
open Surface.Beltrami
open Quasiconformal.Tensor

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X} {q : QuadraticDifferential P} {k : ℝ} {μ : Ball X}

/-- No essential norm is lost at the zero set. It suffices to test in
a single open coordinate disk on which q does not vanish. -/
theorem _root_.Quasiconformal.Tensor.TensorOf.norm_eq (h : TensorOf q k μ)
    (nz : ∃ x, x ∉ q.zeroLocus) : ‖μ.val‖ = k := by
  obtain ⟨x,hx⟩ := nz
  let e : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩
  let p := localParam x
  have xe : x ∈ e.val.source := mem_chart_source _ _
  have a := e.val.map_source xe
  have ne : q.coeff e (e.val x) ≠ 0 := mt (q.at_chart e xe).mpr hx
  have an := q.analytic e _ a (fun t => ne (q.zero_off e _ (.inr t)))
  obtain ⟨r,hr,u⟩ := Metric.eventually_nhds_iff.mp
    ((e.val.open_target.eventually_mem a).and (an.continuousAt.eventually_ne ne))
  let s := Metric.ball (e.val x) r
  have pos : volume s ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
  have : NeZero (volume.restrict s) := ⟨mt Measure.restrict_eq_zero.mp pos⟩
  obtain ⟨z,hz,b,c⟩ := ((ae_restrict_mem (μ := volume) (show MeasurableSet s from
    measurableSet_ball)).and ((ae_restrict_of_ae (h.2 p)).and
      (ae_restrict_of_ae (Surface.Beltrami.ae_bound (μ.val p))))).exists
  obtain ⟨zt,non⟩ := u (show dist z (e.val x) < r from hz)
  have idn : e.val ∘ p.f =ᶠ[𝓝 z] id :=
    (e.val.open_target.eventually_mem zt).mono fun _ v => e.val.right_inv v
  have f := b zt e (e.val.map_target zt)
  dsimp only at f
  rw [idn.deriv_eq,deriv_id,one_pow,mul_one,show e.val (p.f z) = z from e.val.right_inv zt] at f
  have kn := (norm_nonneg _).trans h.1
  have eq : ‖μ.val p z‖ = k := by
    rw [f,norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg kn,
        Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr non)
  exact le_antisymm h.1 (eq.ge.trans (c.trans (μ.val.norm_coe_le_norm _)))
end

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {A : SphereMarking S} {q : QuadraticDifferential (A.val '' P)}

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
/-- This is a transport lemma. To instantiate it with measured
foliations one needs density of weighted curves and continuity of
the differential assigned to the limiting foliation. -/
theorem cylinderLimit_of_closure {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    (F : T → QuadraticDifferential (A.val '' P)) {D : Set T} {x : T}
    (cl : x ∈ closure D) (one : ∀ y ∈ D, OneCylinder A (F y))
    (nz : ∃ z, z ∉ (F x).zeroLocus)
    (ct : ∀ z ∉ A.val '' P, ∀ e : Coordinate Y, z ∈ e.val.source →
      ContinuousAt (fun y => (F y).coeff e (e.val z)) x) : CylinderLimit A (F x) := by
  obtain ⟨a,ha,t⟩ := mem_closure_iff_seq_limit.mp cl
  refine ⟨(F x).zeroLocus,F ∘ a,(F x).finite_zeros nz,?_,?_,fun n => one _ (ha n)⟩
  · exact fun z hz e h => mt ((F x).at_chart e h).mpr hz
  · intro z hz e h
    have hp : z ∉ A.val '' P := fun m => hz (((F x).at_chart e h).mpr
      ((F x).zero_off e _ (.inr (by rwa [e.val.left_inv h]))))
    exact (ct z hp e h).tendsto.comp t

variable [CompactSpace S] {M : MarkedRiemannSurface S P} {K : ℝ} {μ : Ball Y}

end Teichmuller.Deformation
end
