/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.TentCoefficients
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticTrace
public import Foundations.Quasiconformal.BeltramiEquation
public import Foundations.Quasiconformal.Beltrami.BeltramiQuotHomeo

@[expose] public section
/-! # The Beltrami quotient for a marked sphere

First define the quotient and its holomorphic plots using only the marked
equivalence relation and the open unit ball. Then compare them to the
normalized configuration charts. A reference marking need only be a
positive homeomorphism. In particular a change of marking is not presumed QC.
-/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace Surface.Beltrami
open SphereQuadratic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S) (A : SphereMarking S)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def projection (μ : Disk) : TeichmullerSpace S F.P :=
  markedPoint F (deform A μ)

/-- The relation only involves biholomorphisms and isotopy relative to P.
In particular equality of the normalized finite label configurations
alone is not used as a substitute for marked equivalence. -/
theorem equivalent_iff (μ ν : Disk) :
    (Setoid.ker (projection F A)).r μ ν ↔
      ∃ h : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm ∧
        SurfaceIsotopicRel ((deform A μ).val.trans h).toContinuousMap
          (deform A ν).val.toContinuousMap F.P :=
  TeichmullerSpace.mk_eq_mk (M := (deform A μ).property.marked F.P)
    (N := (deform A ν).property.marked F.P)

abbrev Space := Quotient (Setoid.ker (projection F A))

def classOf (μ : Disk) : Space F A := Quotient.mk _ μ

/-- The quotient complex structure, specified by the germs of its plots.
There is no atlas or metric in this definition. -/
def Plot (t : E) (v : E → Space F A) : Prop :=
  ∃ m : E → Disk, Family t m ∧ v =ᶠ[𝓝 t] classOf F A ∘ m

variable [CompactSpace S]

omit [CompactSpace S] in
/-- Choose one QC representative at t. Postcomposing its marked
isotopy by the motion keeps the correct marking class on every slice. -/
theorem lift_tent {t : E} {a : E → SphereMarking S}
    (tent : Tent.Germ t a) :
    ∃ m : E → Disk, Family t m ∧ markedPoint F ∘ a =ᶠ[𝓝 t] projection F A ∘ m := by
  let := teichMetric F
  let := F.sphere.some.symm.compactSpace
  let X : Frame S := ⟨A.val,A.property⟩
  let Z : Frame S := ⟨(a t).val,(a t).property⟩
  obtain ⟨_,g,qg,ig⟩ := sphere_extremal F X Z
  let h (z : E) := (a t).val.symm.trans (a z).val
  let b : E → SphereMarking Y := fun z =>
    ⟨g.trans (h z), ((Positive.of_marking qg.2.1).trans
      ((Positive.of_marking (a t).property).symm.trans (Positive.of_marking (a z).property))).marking⟩
  obtain ⟨n,p,R,d,hr,dt,dd,ea⟩ := tent
  obtain ⟨m,hm,ev⟩ := tent_coefficients g qg p hr dt dd
  refine ⟨m,hm,?_⟩
  filter_upwards [ev] with z hz
  symm
  let e := (solution (m z)).val.symm.trans (b z).val
  have be : (b z).val = g.trans (Tent.maps p R (d z)) := by
    ext1 y
    change (a z).val ((a t).val.symm (g y)) = _
    rw [ea z]
    simp
  have de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := by
    unfold e
    rw [be]
    exact hz
  apply (TeichmullerSpace.mk_eq_mk (M := (deform A (m z)).property.marked F.P)
    (N := (a z).property.marked F.P)).mpr
  refine ⟨e,de,inverse_holomorphic de,?_⟩
  change SurfaceIsotopicRel ((deform A (m z)).val.trans e).toContinuousMap
    (a z).val.toContinuousMap F.P
  have first : ((deform A (m z)).val.trans e).toContinuousMap =
      (h z).toContinuousMap.comp (X.a.trans g).toContinuousMap := by
    ext x
    change (b z).val ((solution (m z)).val.symm ((solution (m z)).val (A.val x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have last : (h z).toContinuousMap.comp Z.a.toContinuousMap = (a z).val.toContinuousMap := by
    ext x
    change (a z).val ((a t).val.symm ((a t).val x)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [first,← last]
  exact ig.postcomp (h z)

/-- A section of the projection over the inverse of each chart, holomorphic
on an open neighborhood of its center. Finite dimensionality is used here. -/
theorem chart_lift (y : TeichmullerSpace S F.P) :
    letI := teichMetric F
    letI := teichAtlas F
    let c := chartAt (LabelSpace F) y
    ∃ m : LabelSpace F → Disk, Family (c y) m ∧ c.symm =ᶠ[𝓝 (c y)] projection F A ∘ m := by
  let := teichMetric F
  let := teichAtlas F
  let := teichAnalytic F
  let : IsManifold 𝓘(ℂ, LabelSpace F) 1 (TeichmullerSpace S F.P) :=
    IsManifold.of_le (n := ω) le_top
  let c := chartAt (LabelSpace F) y
  have src : y ∈ c.source := mem_chart_source _ _
  have dc := mdifferentiable_chart (I := 𝓘(ℂ, LabelSpace F)) y
  have inv : ∀ᶠ z in 𝓝 (c y),
      MDifferentiableAt 𝓘(ℂ, LabelSpace F) 𝓘(ℂ, LabelSpace F) c.symm z :=
    (c.open_target.eventually_mem (c.map_source src)).mono fun _ h => dc.mdifferentiableAt_symm h
  obtain ⟨a,_,eq,tent⟩ := tent_motion_forward F (c y) c.symm (continuous_marking F _) inv
  obtain ⟨m,hm,e⟩ := lift_tent F A tent
  exact ⟨m,hm,eq.trans e⟩

theorem local_sections :
    letI := teichMetric F
    ∀ y : TeichmullerSpace S F.P, ∃ g : TeichmullerSpace S F.P → Disk,
      ContinuousAt g y ∧ ∀ᶠ z in 𝓝 y, projection F A (g z) = z := by
  let := teichMetric F
  let := teichAtlas F
  apply localSections_of_chartLifts (projection F A) (LabelSpace F)
  intro y
  obtain ⟨m,hm,eq⟩ := chart_lift F A y
  exact ⟨m,IsInducing.subtypeVal.continuousAt_iff.mpr hm.self_of_nhds.continuousAt,eq.symm⟩

end Surface.Beltrami
end
