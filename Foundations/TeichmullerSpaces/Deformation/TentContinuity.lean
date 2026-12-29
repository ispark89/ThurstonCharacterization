/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.SphereCharts17
public import Foundations.Quasiconformal.Beltrami.TentCoefficients

@[expose] public section
open Surface Surface.FiniteType
/-! # Continuity of the local section of normalized sphere coordinates

The affine identity has Beltrami coefficient zero. Therefore displacing
the labels by a tent gives a coefficient lift based at zero. Continuity
of the marked projection there implies continuity of the tent section. -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Deformation
open SphereQuadratic Surface.Beltrami

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

section
variable {ι : Type} [Fintype ι]

/-- Displace an arbitrary finite collection of points in a single affine chart. -/
def displacedPoint (P : Set S) (A : Frame S) (p : ι → ℂ) (R : ℝ) (d : ι → ℂ) :
    TeichmullerSpace S P := TeichmullerSpace.mk ((tentFrame A p R d).pos.marked P)

omit [CompactSpace S] in
private theorem tent_eq_projection (A : Frame S) (p : ι → ℂ) (R : ℝ) (d : ι → ℂ)
    (μ : Disk) (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      ((solution μ).val.symm.trans (Tent.maps p R d))) :
    displacedPoint P A p R d = sphereProjection P A μ.val := by
  have m : inDisk μ.val = μ := Subtype.ext (inDisk_val μ.property)
  refine Eq.trans ?_ (congrArg (fun ν : Disk =>
    TeichmullerSpace.mk ((deform ⟨A.a,A.pos⟩ ν).property.marked P)) m.symm)
  symm
  let e := (solution μ).val.symm.trans (Tent.maps p R d)
  apply (TeichmullerSpace.mk_eq_mk (M := (deform ⟨A.a,A.pos⟩ μ).property.marked P)
    (N := (tentFrame A p R d).pos.marked P)).mpr
  refine ⟨e,h,inverse_holomorphic h,?_⟩
  change SurfaceIsotopicRel ((A.a.trans (solution μ).val).trans e).toContinuousMap
    (tentFrame A p R d).a.toContinuousMap P
  have eq : (A.a.trans (solution μ).val).trans e = (tentFrame A p R d).a := by
    ext1 x
    change Tent.maps p R d ((solution μ).val.symm ((solution μ).val (A.a x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [eq]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => (tentFrame A p R d).a.isHomeomorph⟩

theorem displaced_continuous (fin : P.Finite) (A : Frame S) (p : ι → ℂ)
    {R : ℝ} (hr : 0 < R) :
    letI := metric fin (Or.inl ⟨A.a⟩)
    ContinuousAt (sphereProjection P A) 0 → ContinuousAt (displacedPoint P A p R) 0 := by
  let := metric fin (Or.inl ⟨A.a⟩)
  intro cp
  obtain ⟨m,hm,center,ev⟩ := tent_coefficients_center (Homeomorph.refl Y)
    (SphereQuadratic.RingQC.ofFT (RingQC.refl _) positiveId) p hr
    (t := (0 : ι → ℂ)) (d := id) rfl (Eventually.of_forall fun _ => differentiableAt_id)
  have zero : (m 0).val = 0 := by
    have e : affine (Homeomorph.refl Y) = id := by ext z; simp [affine]
    rw [e] at center
    apply Lp.ext
    filter_upwards [center,Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)] with z hz he
    rw [he]
    simpa [dbar,dz,Complex.I_mul_I] using hz.symm
  have cont : ContinuousAt (sphereProjection P A ∘ fun d => (m d).val) 0 :=
    ContinuousAt.comp (by rw [zero]; exact cp) hm.self_of_nhds.continuousAt
  apply cont.congr_of_eventuallyEq
  filter_upwards [ev] with d hd
  exact tent_eq_projection A p R d (m d) hd

end

theorem tent_continuous (fin : P.Finite) (A : Frame S) (p : Model 0 P)
    {R : ℝ} (hr : 0 < R) :
    letI := metric fin (Or.inl ⟨A.a⟩)
    ContinuousAt (sphereProjection P A) 0 → ContinuousAt (tentPoint A p R) 0 :=
  displaced_continuous fin A p hr

/-- The only continuity input is at the origin of the coefficient ball. -/
def SphereProjectionInputs (fin : P.Finite) (ft : Surface.HasFiniteType S) : Prop :=
  letI := metric fin ft
  (P.ncard < 3 → Subsingleton (TeichmullerSpace S P)) ∧
  (3 ≤ P.ncard → ∃ o : LabelOrder P,
    (∀ x : TeichmullerSpace S P, ∃ A z, o.Presents A x z) ∧
    ∀ A x z, o.Presents A x z → ContinuousAt (sphereProjection P A) 0)

end Teichmuller.Deformation
end
