/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.MomentDual
public import Foundations.TeichmullerSpaces.Deformation.SphereProjectionAtlas
public import Foundations.Quasiconformal.BeltramiDual

@[expose] public section
open Surface Surface.FiniteType Thurston Thurston.Sphere Set Function Filter Topology
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Teichmuller.Deformation
open Surface.SphereQuadratic Surface.Beltrami Gardiner
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- Changing the frame by a conformal identification pulls back coefficients
linearly. The trace formula transports the annihilator at the same time. -/
theorem change_projection (fin : P.Finite) {A B : Frame S}
    (h : TeichmullerSpace.mk (B.pos.marked P) = TeichmullerSpace.mk (A.pos.marked P)) :
    ∃ L : Coeff →L[ℂ] Coeff, sphereProjection P A =ᶠ[𝓝 0] sphereProjection P B ∘ L ∧
      ∀ μ, (∀ q : Q (A.a '' P), sphereTest μ q = 0) →
        ∀ q : Q (B.a '' P), sphereTest (L μ) q = 0 := by
  obtain ⟨t,dt,_,iso⟩ := TeichmullerSpace.mk_eq_mk.mp h
  change Y ≃ₜ Y at t
  change SurfaceIsotopicRel (B.a.trans t).toContinuousMap A.a.toContinuousMap P at iso
  have deg : RationalDegree t 1 := by
    refine ⟨rationalOnSphere_of_mdifferentiable dt ((finite_singleton _).preimage t.injective.injOn),
      one_pos,Eventually.of_forall fun y => ?_⟩
    rw [show t ⁻¹' {y} = {t.symm y} by ext z; exact t.eq_symm_apply.symm,ncard_singleton]
  let L := pull deg.1 deg.finite
  refine ⟨L,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Coeff) one_pos] with μ sm
    let m : Disk := ⟨μ,sm⟩
    let n := pullDisk deg.1 deg.finite m
    have eq : inDisk μ = m := Subtype.ext (inDisk_val sm)
    have eq' : inDisk (L μ) = n := Subtype.ext (inDisk_val n.property)
    change sphereProjection P A μ = sphereProjection P B (L μ)
    let π (B : Frame S) (m : Disk) := TeichmullerSpace.mk ((deform ⟨B.a,B.pos⟩ m).property.marked P)
    change π A (inDisk μ) = π B (inDisk (L μ))
    rw [eq,eq']
    let u := (solution m).val
    let v := (solution n).val
    let g := (v.symm.trans t).trans u
    have dg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := holomorphic_square deg.1 deg.finite (solves m)
    symm
    apply TeichmullerSpace.mk_eq_mk.mpr
    refine ⟨g,dg,inverse_holomorphic dg,?_⟩
    change SurfaceIsotopicRel ((B.a.trans v).trans g).toContinuousMap
      (A.a.trans u).toContinuousMap P
    have e : (B.a.trans v).trans g = (B.a.trans t).trans u := by
      ext x
      change u (t (v.symm (v (B.a x)))) = u (t (B.a x))
      rw [v.symm_apply_apply]
    rw [e]
    exact iso.postcomp u
  · intro μ k q
    have maps : MapsTo t (B.a '' P) (A.a '' P) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,(eqOn_of_isotopic iso hx).symm⟩
    obtain ⟨r,hr⟩ := External.trace_regular deg (fin.image A.a) (fin.image B.a) maps
      (fun _ _ => ⟨_,univ_mem,t.injective.injOn⟩) q
    unfold sphereTest L
    rw [test_pull deg (fin.image A.a) (fin.image B.a) q r hr]
    exact k r

/-- In a frame normalized at the chosen labels, the coordinate germ is
exactly the vector of normalized MRMT evaluations. -/
theorem normalized_derivative (fin : P.Finite) {o : LabelOrder P} {B : Frame S}
    {x : TeichmullerSpace S P} {z : Model 0 P} (pres : o.Presents B x z)
    (c : TeichmullerSpace S P → Model 0 P)
    (read : ∀ y, ∃ A, o.Presents A y (c y)) :
    HasStrictFDerivAt (c ∘ sphereProjection P B) (positionD z) 0 ∧
    Surjective (positionD z) ∧ ∀ v, (∀ q : Q (B.a '' P), sphereTest v q = 0) → positionD z v = 0 := by
  have germ : c ∘ sphereProjection P B =ᶠ[𝓝 0] position z := by
    filter_upwards [Metric.ball_mem_nhds (0 : Coeff) one_pos] with μ sm
    obtain ⟨A,hA⟩ := read (sphereProjection P B μ)
    change c (sphereProjection P B μ) = _
    rw [same_labels hA (moved_spec pres μ)]
    funext i
    change south ((solutionMap (inDisk μ).val).val (B.a (o.l i))) = _
    rw [pres.2.2.2.2 i,inDisk_val sm]
    rfl
  refine ⟨(position_strict z).congr_of_eventuallyEq germ.symm,?_⟩
  obtain ⟨_,ma,mb,mc,ml⟩ := pres
  have inj := B.a.injective.comp (Subtype.val_injective (p := (· ∈ P)))
  have good (i) : o.l i ∉ ({o.a,o.b,o.c} : Set P) :=
    show o.l i ∈ ({o.a,o.b,o.c} : Set P)ᶜ from o.rest ▸ mem_range_self i
  have one (i) : z i ≠ 1 := fun a => good i (by
    rw [show o.l i = o.b from inj ((ml i).trans ((congrArg OnePoint.some a).trans mb.symm))]
    simp)
  have zero (i) : z i ≠ 0 := fun a => good i (by
    rw [show o.l i = o.a from inj ((ml i).trans ((congrArg OnePoint.some a).trans ma.symm))]
    simp)
  have neq : Injective z := fun i j a =>
    o.l.injective (inj ((ml i).trans ((congrArg OnePoint.some a).trans (ml j).symm)))
  have fp := fin.image B.a
  have hi : ∞ ∈ B.a '' P := ⟨_,o.c.property,mc⟩
  have h0 : (0:ℂ) ∈ nodes fp := (mem_nodes fp _).mpr ⟨_,o.a.property,ma⟩
  have h1 : (1:ℂ) ∈ nodes fp := (mem_nodes fp _).mpr ⟨_,o.b.property,mb⟩
  have hw (i) : z i ∈ nodes fp := (mem_nodes fp _).mpr ⟨_,(o.l i).property,ml i⟩
  have card : Fintype.card (Fin (dim 0 P.ncard)) = (B.a '' P).ncard - 3 := by
    rw [Fintype.card_fin,ncard_image_of_injective _ B.a.injective]; simp [dim]
  let := sphereNormedGroup fp
  let := sphereNormedSpace fp
  obtain ⟨e,pair⟩ := normalized_cotangent fp hi h0 h1 z neq hw zero one card
  constructor
  · intro y
    obtain ⟨v,h⟩ := smooth_velocity_onto fp hi h0 h1 finite_empty z neq hw zero one y
    exact ⟨v.val,funext fun i => (positionD_apply z v.val i).trans (h i)⟩
  intro v k
  apply e.injective
  rw [map_zero]
  apply ContinuousLinearMap.coe_injective
  apply complex_dual_ext
  intro q
  exact (pair v q).trans (k q)

/-- Both changes of frame are used. One transports the kernel and the
other shows that no tangent directions were lost. -/
theorem frame_derivative (fin : P.Finite) (A : Frame S)
    (c : TeichmullerSpace S P → Model 0 P)
    (read : 3 ≤ P.ncard → ∃ o : LabelOrder P, ∀ y, ∃ B, o.Presents B y (c y)) :
    ∃ D : Coeff →L[ℂ] Model 0 P, HasStrictFDerivAt (c ∘ sphereProjection P A) D 0 ∧
      Surjective D ∧ ∀ v, (∀ q : Q (A.a '' P), sphereTest v q = 0) → D v = 0 := by
  by_cases h : 3 ≤ P.ncard
  case neg =>
    have dim0 : dim 0 P.ncard = 0 := by simp [dim]; omega
    have : IsEmpty (Fin (dim 0 P.ncard)) := by rw [dim0]; infer_instance
    refine ⟨0,?_,fun y => ⟨0,Subsingleton.elim _ _⟩,fun _ _ => rfl⟩
    have e : c ∘ sphereProjection P A = fun _ => (0 : Model 0 P) :=
      funext fun _ => Subsingleton.elim _ _
    rw [e]
    exact hasStrictFDerivAt_const _ _
  obtain ⟨o,rep⟩ := read h
  obtain ⟨B,pres⟩ := rep (TeichmullerSpace.mk (A.pos.marked P))
  obtain ⟨db,sb,kb⟩ := normalized_derivative fin pres c rep
  obtain ⟨L,l,k⟩ := change_projection fin pres.1.symm
  obtain ⟨R,r,_⟩ := change_projection fin pres.1
  let J := positionD (c (TeichmullerSpace.mk (A.pos.marked P)))
  let D := J.comp L
  have da : HasStrictFDerivAt (c ∘ sphereProjection P A) D 0 := by
    have d : HasStrictFDerivAt (c ∘ sphereProjection P B) J (L 0) := by rw [map_zero]; exact db
    exact (d.comp 0 L.hasStrictFDerivAt).congr_of_eventuallyEq (l.fun_comp c).symm
  refine ⟨D,da,?_,fun v hv => kb _ (k v hv)⟩
  have d : HasStrictFDerivAt (c ∘ sphereProjection P A) D (R 0) := by rw [map_zero]; exact da
  have j : J = D.comp R := db.hasFDerivAt.unique
    ((d.comp 0 R.hasStrictFDerivAt).congr_of_eventuallyEq (r.fun_comp c).symm).hasFDerivAt
  intro y
  obtain ⟨v,hv⟩ := sb y
  exact ⟨R v,(DFunLike.congr_fun j.symm v).trans hv⟩

end Teichmuller.Deformation
end
