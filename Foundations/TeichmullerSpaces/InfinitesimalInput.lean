/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.GeometryBase
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation
public import Foundations.Quasiconformal.Tensor.SurfaceProjection

public import Foundations.Quasiconformal.Tensor.SurfaceTensors
public import Foundations.TeichmullerSpaces.Deformation.LocalDuality

@[expose] public section
/-! # The infinitesimal Teichmüller norm at one marked surface

Use the integral of the product of a coefficient and a quadratic differential
in both presentations. On the sphere the affine chart misses one null point.
The cotangent norm is twice the area (DH p. 271). The pairing is
twice the real part of the integral, so its dual norm agrees with the
normalization δ = (log K)/2.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology MeasureTheory
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace Surface
open SphereQuadratic

namespace Beltrami

open scoped Classical in
def inDisk (μ : Coeff) : Disk :=
  if h : μ ∈ Metric.ball (0 : Coeff) 1 then ⟨μ,h⟩ else ⟨0,Metric.mem_ball_self one_pos⟩

theorem inDisk_val {μ : Coeff} (h : μ ∈ Metric.ball (0 : Coeff) 1) : (inDisk μ).val = μ :=
  by rw [inDisk,dite_eq_left h]

theorem solution_origin : (solution (inDisk 0)).val = Homeomorph.refl Y := by
  symm
  apply unique_solution (μ := inDisk 0) _ ⟨rfl,rfl,rfl⟩
  refine ⟨⟨1,RingQC.ofFT (Surface.FiniteType.RingQC.refl _) positiveId⟩,?_⟩
  rw [inDisk_val (Metric.mem_ball_self one_pos)]
  have e : affine (Homeomorph.refl Y) = id := by ext z; simp [affine]
  unfold Equation
  rw [e]
  filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)] with z hz
  refine ⟨differentiableAt_id,?_⟩
  change (0 : Coeff) z = 0 at hz
  simp [dbar,Complex.I_mul_I]

end Beltrami

namespace FiniteType
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- In a finite chart cover, assign each point to the first chart containing it. -/
def chartTile {n : ℕ} (e : Fin n → X) (i : Fin n) : Set ℂ :=
  {z | z ∈ (chartAt ℂ (e i)).target ∧
    ∀ j, j < i → (chartAt ℂ (e i)).symm z ∉ (chartAt ℂ (e j)).source}

/-- Pair a quadratic differential with a compatible L∞ tensor. The chart partition is chosen from a finite subcover of X. -/
def tensorPair [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] {P : Set X}
    (q : QuadraticDifferential P) (v : Quasiconformal.Tensor.tensors X) : ℂ :=
  let t := (CompactSpace.elim_nhds_subcover (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ x))).choose
  let e : Fin (Fintype.card ↥t) → X := fun i => ((Fintype.equivFin ↥t).symm i).val
  ∑ i, ∫ z in chartTile e i,
    q.coeff ⟨chartAt ℂ (e i), chart_mem_atlas ℂ (e i)⟩ z * v.val (Quasiconformal.Tensor.localParam (e i)) z

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]

open _root_.Surface.Beltrami
/-- A marked projection on a neighbourhood of zero in the affine model. -/
def sphereProjection (P : Set S) (A : Frame S) (μ : Coeff) : TeichmullerSpace S P :=
  TeichmullerSpace.mk ((deform ⟨A.a,A.pos⟩ (inDisk μ)).property.marked P)

theorem sphere_origin (P : Set S) (A : Frame S) :
    sphereProjection P A 0 = TeichmullerSpace.mk (A.pos.marked P) := by
  have e : deform ⟨A.a,A.pos⟩ (inDisk 0) = (⟨A.a,A.pos⟩ : SphereMarking S) := by
    apply Subtype.ext
    change A.a.trans (solution (inDisk 0)).val = A.a
    rw [solution_origin]
    rfl
  exact congrArg (fun a : SphereMarking S => TeichmullerSpace.mk (a.property.marked P)) e

/-- Fix all the coordinate data including the norm and scalar action.
Both descriptions use the DH norm and the correspondingly scaled pairing. -/
inductive Coordinates (P : Set S) [CompactSpace S] :
    {B Q : Type} → [NormedAddCommGroup B] → [NormedSpace ℂ B] →
    (B → TeichmullerSpace S P) → (Q → ℝ) → (Q → B → ℝ) → Prop
  | intrinsic (A : Quasiconformal.Tensor.Base S) (I : Quasiconformal.Tensor.Integration A) :
      letI := A.f.compactSpace
      Coordinates P (Quasiconformal.Tensor.projection I P ∘ Quasiconformal.Tensor.asBall)
        (fun q : QuadraticDifferential (A.f '' P) => 2 * q.area univ)
        (fun q v => 2 * (tensorPair q v).re)
  | affine (A : Frame S) :
      Coordinates P (sphereProjection P A) (fun q : Q (A.a '' P) => dhNorm q)
        (fun q μ => 2 * test q μ 1)

end FiniteType

end Surface
end
