/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FrameChange
public import Foundations.TeichmullerSpaces.Hubbard.SourceArea
public import Foundations.TeichmullerSpaces.Hubbard.TargetArea
public import Foundations.TeichmullerSpaces.Hubbard.Uniqueness

@[expose] public section
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g : X ≃ₜ Z}
open RiemannSurface.Flat

variable [SecondCountableTopology Z] [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Z] [BorelSpace Z] {h : X ≃ₜ Z} {pos : 0 < K}

/-- Intrinsic horizontal speed read in at least one pair of preferred
charts at each point. Frame changes identify this with the speed in
every natural parameter at differentiability points. -/
def HorizontalSpeed (C : StretchAtlas (opposite q) h pos) (g : X ≃ₜ Z) (H : X → ℝ) : Prop :=
  ∀ t : X, ∃ (x : X) (y : Z), t ∈ (chartAt ℂ x).source ∧ g t ∈ (chartAt ℂ y).source ∧
    H t = (quantities q g C.targetLength x y t).1

/-- Construct the flat differential fields for every oriented comparison
map. The normalized source density and the transported density, including
all compatibility and change-of-variables assertions, are constructed
from the original unit differential and paired atlas. -/
theorem comparison_fields (C : StretchAtlas (opposite q) h pos)
    (fin : P.Finite) (area : q.area univ = 1)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g) :
    ∃ H J : X → ℝ, Measurable H ∧ Measurable J ∧
      HorizontalSpeed C g H ∧ FlatIntegrals q g K C.sourceArea H J := by
  let := C.source_finite
  let := C.scaled_target_finite
  have norm := (opposite_area q univ).trans area
  have cov : Covariant C.targetLength := fun _ _ _ ha hb => C.targetLength_change_at ha hb
  obtain ⟨W,mW,hw⟩ := choose_quantities fin q g C.targetLength_measurable
  refine ⟨fun t => (W t).1,fun t => (W t).2,mW.fst,mW.snd,?_,?_⟩
  · intro t
    obtain ⟨x,y,hx,hy,eq⟩ := hw t
    exact ⟨x,y,hx,hy,congrArg Prod.fst eq⟩
  apply NaturalArea.flatIntegrals_of_transfer b bs orient qc fin
    (NaturalArea.opposite_iff.mp C.source_natural_area) area pos C.targetLength
    C.targetLength_chartDensity (C.scaled_target_mass norm) C.targetLength_measurable mW.snd
  intro x y
  let a := chartAt ℂ x
  let d := chartAt ℂ y
  have ef := (((finite_singular_of_area norm).image h).image g.symm).image a
  filter_upwards [preferred_sharp b bs g orient qc x y,NaturalArea.coeff_ae_ne_zero area x,
    compl_mem_ae_iff.mpr (ef.measure_zero volume)] with z hz nz out ha hd
  let t := a.symm z
  have az : a t = z := a.right_inv ha
  have reg : g t ∉ h '' singularSet (opposite q) := fun e =>
    out ⟨g.symm (g t),mem_image_of_mem g.symm e,by rw [g.symm_apply_apply,az]⟩
  have rp : 0 < C.targetLength y (d (g t)) :=
    C.targetLength_pos y _ (d.map_source hd) (by rwa [d.left_inv hd])
  obtain ⟨x',y',hx',hy',eq⟩ := hw t
  have df : DifferentiableAt ℝ (rep g x y) (a t) := by rw [az]; exact (hz ha hd).1
  have no : coeff q x (a t) ≠ 0 := by rw [az]; exact nz ha
  have tr := transport_frame cov (a.map_target ha) hx' hd hy' df no
  change ∃ (u : ℂ) (T : ℂ →L[ℝ] ℂ), u ≠ 0 ∧ u^2 = -coeff q x (a t) ∧
    fderiv ℝ (rep g x y) (a t) = T.comp (scale u) ∧
    C.targetLength y (d (g t)) * ‖T 1‖ = (quantities q g C.targetLength x' y' t).1 ∧
    C.targetLength y (d (g t)) ^ 2 * jac T = (quantities q g C.targetLength x' y' t).2 at tr
  rw [az,← eq] at tr
  obtain ⟨u,T,nu,sq,de,sp,ja⟩ := tr
  exact ⟨u,T,nu,sq,rp,de,sp,ja⟩

section
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]
variable [SecondCountableTopology X]

/-- Keep the prescribed tensor and the atlas tied to the same differential. -/
theorem paired_atlas {μ : Ball X}
    (area : q.area univ = 1) (dir : TensorOf q ((K-1)/(K+1)) μ) (sol : Solves μ h) :
    Nonempty (StretchAtlas (opposite q) h pos) := by
  have fin := finite_singular_of_area ((opposite_area q univ).trans area)
  have loc (x : X) (hx : x ∉ singularSet (opposite q)) :
      ∃ (D : Set ℂ) (f : ℂ → X), IsOpen D ∧ 0 ∈ D ∧ f 0 = x ∧
        NaturalDevelopment (opposite q) D f ∧ InjOn f D ∧ IsOpen (f '' D) := by
    rw [singularSet_opposite] at hx
    obtain ⟨D,f,k,op,z0,fx,nat,inj,im,_⟩ := regular_stretch pos dir sol hx
    exact ⟨D,f,op,z0,fx,nat,inj,im⟩
  let R := (singularSet (opposite q))ᶜ
  have nonempty : R.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let e := chartAt ℂ x
    have inf := infinite_of_mem_nhds (e x)
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))
    by_contra emp
    apply inf
    apply (fin.image e).subset
    intro z hz
    exact ⟨e.symm z,by by_contra no; exact emp ⟨e.symm z,no⟩,e.right_inv hz⟩
  let : Nonempty R := nonempty.to_subtype
  choose D f op z0 center nat inj im using fun x : R => loc x.val x.property
  have cover : R ⊆ ⋃ x : R, f x '' D x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,0,z0 _,center _⟩
  obtain ⟨a,ca⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover
    (fun x => f x '' D x) im cover
  refine ⟨⟨D ∘ a,f ∘ a,fun n => op _,fun n => nat _,fun n => inj _,
    fun n => im _,Subset.antisymm ?_ ca,fun n => transported_development pos dir sol (op _) (nat _)⟩⟩
  apply iUnion_subset
  rintro n _ ⟨z,hz,rfl⟩
  exact (nat (a n)).avoids_singularSet hz

end

end Teichmuller.Hubbard
