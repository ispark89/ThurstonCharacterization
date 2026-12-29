/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AffineChange

@[expose] public section
open Surface Surface.FiniteType
/-! # Integrating a compatible Beltrami tensor in charts

Every preferred coordinate is postcomposed with its normalized planar
Ahlfors–Bers solution. On overlaps, uniqueness in local coordinates makes
the coordinate changes holomorphic. The underlying topological space
and all the original chart sources are unchanged.
-/

open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  (μ : Ball X)

/-- The tensor in one preferred coordinate, with its zero extension
outside the coordinate domain. -/
def coefficientAt (x : X) : Disk :=
  ⟨μ.val (localParam x), mem_ball_zero_iff.mpr (local_norm _ _)⟩

def deformedChart (x : X) : OpenPartialHomeomorph X ℂ :=
  (chartAt ℂ x).transHomeomorph (planeSolution (coefficientAt μ x))

@[instance_reducible] def deformedAtlas : ChartedSpace ℂ X where
  atlas := Set.range (deformedChart μ)
  chartAt := deformedChart μ
  mem_chart_source x := mem_chart_source ℂ x
  chart_mem_atlas _ := Set.mem_range_self _

/-- Compatibility of the tensor is precisely the relation between the two
coefficients on an overlap of original coordinates. -/
theorem deformed_transition (x y : X) :
    let e := (deformedChart μ x).symm.trans (deformedChart μ y)
    AnalyticOnNhd ℂ e e.source := by
  let a := chartAt ℂ x
  let b := chartAt ℂ y
  let e := a.symm.trans b
  let u := planeSolution (coefficientAt μ x)
  let v := planeSolution (coefficientAt μ y)
  let f := (deformedChart μ x).symm.trans (deformedChart μ y)
  have he : DifferentiableOn ℂ e e.source := by
    intro z hz
    have t : AnalyticAt ℂ (b ∘ a.symm) (a (a.symm z)) :=
      analyticInCharts (f := id) (p := x) (q := y) (x := a.symm z)
        mdifferentiable_id (a.map_target hz.1) hz.2
    rw [a.right_inv hz.1] at t
    exact t.differentiableAt.differentiableWithinAt
  have ce := μ.property.1.2 (localParam x) (localParam y) e.source e.open_source
    (fun _ hz => hz.1) e he (fun z hz => b.map_source hz.2)
    (fun z hz => (b.left_inv hz.2).symm)
  have df := affine_change (μ := coefficientAt μ x) (ν := coefficientAt μ y)
    e.open_source he e.injOn ce
  have incl : f.source ⊆ u '' e.source := fun w hw =>
    ⟨u.symm w,⟨hw.1,hw.2⟩,u.apply_symm_apply _⟩
  exact fun z hz => (df.mono incl).analyticAt (f.open_source.mem_nhds hz)

/-- Every compatible tensor defines a complex atlas on the same underlying
surface. Compactness and a genus restriction are unnecessary. -/
theorem deformed_analytic :
    letI := deformedAtlas μ
    IsManifold 𝓘(ℂ) ω X := by
  have trans := deformed_transition μ
  let := deformedAtlas μ
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa only [mfld_simps] using
    (trans x y).contDiffOn_of_completeSpace (n := ω)

/-- The identity, from the old complex structure to the new one, solves
the equation in every pair of corresponding preferred coordinates. -/
theorem deformed_chart_equation (x : X) :
    let a := chartAt ℂ x
    let f := deformedChart μ x ∘ a.symm
    ∀ᵐ z : ℂ, z ∈ a.target →
      DifferentiableAt ℝ f z ∧ dbar (fderiv ℝ f z) = μ.val (localParam x) z * dz (fderiv ℝ f z) := by
  intro a f
  let b := coefficientAt μ x
  filter_upwards [(solves b).2] with z hz h
  have e : f =ᶠ[𝓝 z] affine (solution b).val := by
    filter_upwards [a.open_target.eventually_mem h] with w hw
    change planeSolution b (a (a.symm w)) = _
    rw [a.right_inv hw,planeSolution_apply]
  rw [e.fderiv_eq]
  exact ⟨hz.1.congr_of_eventuallyEq e,hz.2⟩

/-- The identity solves the tensor equation in *all* finite holomorphic
parameters, including branched ones, and all deformed target charts. -/
theorem deformed_equation (p : Param X) (y : X) :
    let d := deformedChart μ y
    let f := d ∘ p.f
    ∀ᵐ z : ℂ, z ∈ p.U → p.f z ∈ d.source →
      DifferentiableAt ℝ f z ∧ dbar (fderiv ℝ f z) = μ.val p z * dz (fderiv ℝ f z) := by
  let c := chartAt ℂ y
  let D := p.U ∩ p.f ⁻¹' c.source
  let h := c ∘ p.f
  have op : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (p.op.mem_nhds hz.1)
      ((p.hol.mdifferentiableAt (p.op.mem_nhds hz.1)).continuousAt (c.open_source.mem_nhds hz.2))
  have dh : DifferentiableOn ℂ h D := by
    let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
    have dc := mdifferentiable_chart (I := 𝓘(ℂ)) y
    intro z hz
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((dc.mdifferentiableAt hz.2).comp z (p.hol.mdifferentiableAt (p.op.mem_nhds hz.1)))).differentiableWithinAt
  have fin (x : ℂ) : (D ∩ h ⁻¹' {x}).Finite := by
    apply (p.fin (c.symm x)).subset
    rintro z ⟨zd,hz⟩
    exact ⟨zd.1,(c.left_inv zd.2).symm.trans (congrArg c.symm (show h z = x from hz))⟩
  have ten := μ.property.1.2 p (localParam y) D op inter_subset_left h dh
    (fun _ hz => c.map_source hz.2) (fun _ hz => (c.left_inv hz.2).symm)
  let b := coefficientAt μ y
  filter_upwards [regular_ae op dh fin,ten,ae_preimage_on_regular h (ae_iff.mp (solves b).2)]
    with z reg co good zu zy
  have zd : z ∈ D := ⟨zu,zy⟩
  have dn := reg zd
  have dif := (dh.analyticAt (op.mem_nhds zd)).hasStrictDerivAt
  have sol := not_not.mp (good ⟨_,dif,dn⟩)
  have d1 : HasFDerivAt h (scale (deriv h z)) z := dif.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have tot := sol.1.hasFDerivAt.comp z d1
  change DifferentiableAt ℝ (affine (solution b).val ∘ h) z ∧
    dbar (fderiv ℝ (affine (solution b).val ∘ h) z) =
      μ.val p z * dz (fderiv ℝ (affine (solution b).val ∘ h) z)
  refine ⟨tot.differentiableAt,?_⟩
  rw [tot.fderiv,co zd]
  have e := change_coordinates _ _ 1 _ dn sol.2
  have one : scale 1 = ContinuousLinearMap.id ℝ ℂ := by
    apply ContinuousLinearMap.ext
    intro w
    exact mul_one w
  rw [one,ContinuousLinearMap.id_comp] at e
  exact e

/-- The planar solution preserves the local orientation. -/
theorem plane_orientation (b : Disk) (z : ℂ) : SameOrientation z id (planeSolution b) := by
  let w := (z : Y)
  let k := chartAt Plane w
  have kw : w ∈ k.source := mem_chart_source _ _
  have sw : w ∈ south.source := by rw [south_source]; exact OnePoint.coe_ne_infty _
  have a := (orientedChart_iff south).mp (oriented (show south ∈ atlas ℂ Y from Or.inl rfl))
    k (chart_mem_atlas _ _) w kw sw
  let u := (solution b).val
  have b₁ : OrientedChart (u.toOpenPartialHomeomorph.trans south) := (solution b).property
  have b₂ := (orientedChart_iff _).mp b₁ k (chart_mem_atlas _ _) w kw
    ⟨trivial,finite_image (normalized b).2.2 z⟩
  have mem : z ∈ south.target := by simpa only [w,south_coe] using south.map_source sw
  apply ((a.symm.trans b₂).chart south.symm mem rfl).congr _ .rfl
  exact Eventually.of_forall fun v => south_coe v

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- The same marking remains positive for the new atlas. -/
theorem deformed_orientation (f : S ≃ₜ X) (hf : IsOrientationPreservingMarking f) :
    letI := deformedAtlas μ
    IsOrientationPreservingMarking f := by
  have orig := (marking_iff f).mp hf
  have pos (y : X) : OrientedChart (f.toOpenPartialHomeomorph.trans (deformedChart μ y)) := by
    let c := f.toOpenPartialHomeomorph.trans (chartAt ℂ y)
    have orient : OrientedChart c := orig _ (chart_mem_atlas ℂ y)
    apply (orientedChart_iff _).mpr
    intro a ha x hx h
    have hx' : x ∈ c.source := h
    apply ((orientedChart_iff _).mp orient a ha x hx hx').trans
    exact (plane_orientation (coefficientAt μ y) (c x)).chart c hx' rfl
  let := deformedAtlas μ
  apply (marking_iff f).mpr
  rintro _ ⟨y,rfl⟩
  exact pos y

/-- The global modulus estimate for the identity between the original
and deformed complex structures, kept separate from the a.e. equation. -/
def DeformedRingQC : Prop :=
  ∃ K, @RingQC X X _ _ _ (deformedAtlas μ) K (Homeomorph.refl X)

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
  MarkedRiemannSurface.secondCountable MarkedRiemannSurface.connected

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]

/-- A marked target for every coefficient on any marked Riemann surface,
with the same topological marking and the same marked points. -/
def deformedMarked {P : Set S} (A : MarkedRiemannSurface S P) (ν : Ball A.X) :
    MarkedRiemannSurface S P where
  X := A.X
  charted := deformedAtlas ν
  analytic := deformed_analytic ν
  f := A.f
  orientation := deformed_orientation ν A.f A.orientation

/-- The global ring estimate is the only additional premise here for
using the deformed atlas as the existing tensor integration data. -/
def integration_of_ringQC (A : Base S) (qc : ∀ ν : Ball A.X, DeformedRingQC ν) :
    Integration A where
  deform ν := deformedMarked A ν
  solves ν := by
    have e : A.f.symm.trans (deformedMarked A ν).f = Homeomorph.refl A.X :=
      A.f.symm_trans_self
    rw [e]
    exact ⟨qc ν,deformed_equation ν⟩

end Quasiconformal.Tensor
end
