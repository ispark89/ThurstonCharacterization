/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.GenusZero
public import Foundations.RiemannSurfaces.UniformizationDefs
public import TeichmullerSpace.Automorphism
public import Mathlib.Analysis.Complex.CoveringMap
@[expose] public section
open Topology TopologicalSpace Filter Set Metric Complex Surface Surface.Collar Thurston
open scoped Manifold ContDiff Classical Thurston.Sphere OnePoint
noncomputable section
namespace Uniformization.Perron

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

lemma subtype_hol (U : Opens X) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → X) := by
  intro x
  refine (inCharts (f := Subtype.val) (mem_chart_source ℂ x)
    (mem_chart_source ℂ x.val)).mpr ⟨continuous_subtypeVal.continuousAt,?_⟩
  apply differentiableAt_id.congr_of_eventuallyEq
  filter_upwards [U.chartAt_subtypeVal_symm_eventuallyEq (H := ℂ) (x := x),
    (chartAt ℂ x.val).open_target.mem_nhds (mem_chart_target ℂ x.val)] with z hz v
  exact (congrArg (chartAt ℂ x.val) hz.symm).trans ((chartAt ℂ x.val).right_inv v)

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic MarkedRiemannSurface.hausdorff MarkedRiemannSurface.connected
  MarkedRiemannSurface.secondCountable UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic

theorem model_of_embedding [T2Space X] (M : MarkedRiemannSurface S P)
    {g : X → M.X} (i : IsEmbedding g) (r : range g = (M.f '' P)ᶜ)
    (d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (C : ∀ Y : Type, [TopologicalSpace Y] → [ChartedSpace ℂ Y] → Prop) (c : C X) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧ C A.X := by
  have b := M.f.symm.isEmbedding.comp i
  have e : range (M.f.symm ∘ g) = Pᶜ := by
    rw [range_comp,r,M.f.symm.image_compl,M.f.image_symm,M.f.injective.preimage_image]
  let a := b.toHomeomorph.trans (Homeomorph.setCongr e)
  let A : UniformizedSurface P := {X := X,mark := a}
  refine ⟨A,?_,c⟩
  change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => M.f (M.f.symm (g x)))
  simpa only [M.f.apply_symm_apply] using d

theorem finite_models (fin : P.Finite) (M : MarkedRiemannSurface S P) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧
      ((P = ∅ ∧ SphereCovered A.X) ∨ PlaneCovered A.X ∨ Nonempty (Cover A.X)) := by
  let U : Opens M.X := ⟨(M.f '' P)ᶜ,(fin.image M.f).isClosed.isOpen_compl⟩
  apply model_of_embedding (X := U) M IsEmbedding.subtypeVal (Subtype.range_val)
    (subtype_hol U) (fun Y _ _ => (P = ∅ ∧ SphereCovered Y) ∨ PlaneCovered Y ∨ Nonempty (Cover Y))
  let : ConnectedSpace U := connected_open_part (fin.image M.f)
  rcases cover_alternative U with s|s
  · left
    refine ⟨?_,s⟩
    by_contra n
    let : NoncompactSpace U := open_part_noncompact (fin.image M.f)
      ((ne_empty_iff_nonempty.mp n).image _)
    obtain ⟨q,h,u,_⟩ := s
    exact noncompact_univ U (by rw [←u.range_eq]; exact isCompact_range h.continuous)
  exact Or.inr s

theorem sphere_model [CompactSpace S] (M : MarkedRiemannSurface S P)
    (s : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0) : Uniformizable M := by
  have k : Nonempty (S ≃ₜ OnePoint ℂ) := s.elim id sphere_of_genus_zero
  let : CompactSpace M.X := M.f.symm.isClosedEmbedding.compactSpace
  exact uniformize_sphere (M.f.symm.trans k.some)


lemma coe_hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) := by
  intro z
  apply (inCharts (f := OnePoint.some) (mem_chart_source ℂ z)
    (mem_chart_source ℂ (z : OnePoint ℂ))).mpr
  refine ⟨OnePoint.continuous_coe.continuousAt,?_⟩
  rw [Sphere.chart_coe]
  have h : Sphere.south ∘ (OnePoint.some : ℂ → OnePoint ℂ) = id := funext Sphere.south_coe
  exact (show DifferentiableAt ℂ (Sphere.south ∘ OnePoint.some) z by rw [h]; exact differentiableAt_id)

lemma plane_self : PlaneCovered ℂ := by
  refine ⟨id,?_,Function.surjective_id,mdifferentiable_id⟩
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact (Homeomorph.refl ℂ).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => finite_singleton x) (fun x _ => ⟨OpenPartialHomeomorph.refl _,trivial,rfl⟩)

lemma punctured_plane (a : ℂ) : PlaneCovered (puncture a) := by
  let h : {z : ℂ // z ≠ 0} ≃ₜ puncture a := (Homeomorph.addRight a).subtype
    (q := fun z => z ∈ puncture a) (by intro z; change z ≠ 0 ↔ z+a ≠ a; simp)
  let g := fun z : ℂ => (⟨cexp z,exp_ne_zero z⟩ : {w : ℂ // w ≠ 0})
  have u : Function.Surjective g := fun w => ⟨log w.val,Subtype.ext (exp_log w.property)⟩
  refine ⟨_,Complex.isCoveringMap_exp.homeomorph_comp h,h.surjective.comp u,?_⟩
  intro z
  apply (inCharts (f := h ∘ g) (mem_chart_source ℂ z)
    (mem_chart_source ℂ ((h ∘ g) z))).mpr
  refine ⟨(h.continuous.comp Complex.isCoveringMap_exp.continuous).continuousAt,?_⟩
  exact (differentiableAt_exp.add_const a : DifferentiableAt ℂ (fun w => cexp w + a) z)

theorem sphere_parabolic [CompactSpace S] (M : MarkedRiemannSurface S P)
    (s : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0)
    (k : P.ncard = 1 ∨ P.ncard = 2) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧ PlaneCovered A.X := by
  obtain ⟨F,d,r⟩ := sphere_model M s
  obtain ⟨x,b⟩ : ∃ x, P = {x} ∨ ∃ y, x ≠ y ∧ P = {x,y} := by
    rcases k with k|k
    · obtain ⟨x,t⟩ := ncard_eq_one.mp k; exact ⟨x,.inl t⟩
    obtain ⟨x,y,n,t⟩ := ncard_eq_two.mp k
    exact ⟨x,.inr ⟨y,n,t⟩⟩
  obtain ⟨T,t,v⟩ := Sphere.send_to_infty (F (M.f x))
  let H := F.trans T
  have dx : H (M.f x) = (∞ : OnePoint ℂ) := v
  let j := H.symm ∘ (OnePoint.some : ℂ → OnePoint ℂ)
  have a : IsEmbedding j := H.symm.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have dj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j :=
    (r.comp (Sphere.inverse_holomorphic t)).comp coe_hol
  have u : range j = {M.f x}ᶜ := by
    unfold j
    rw [range_comp,←OnePoint.compl_infty,H.symm.image_compl,image_singleton,←dx,H.symm_apply_apply]
  rcases b with b|⟨y,n,b⟩
  · exact model_of_embedding M a (by rw [u,congrArg (Set.image M.f) b,image_singleton]) dj PlaneCovered plane_self
  obtain ⟨w,hw⟩ := (show M.f y ∈ range j by rw [u]; exact fun e => n (M.f.injective e).symm)
  have l : range (j ∘ (Subtype.val : puncture w → ℂ)) = (M.f '' P)ᶜ := by
    rw [range_comp,Subtype.range_val,congrArg (Set.image M.f) b,image_insert_eq,image_singleton]
    change j '' {w}ᶜ = _
    ext z
    simp only [mem_image,mem_compl_iff,mem_singleton_iff,mem_insert_iff]
    constructor
    · rintro ⟨t,nt,rfl⟩ (q|q)
      · have o := mem_range_self (f := j) t
        rw [u] at o
        exact o q
      exact nt (a.injective (q.trans hw.symm))
    intro l
    obtain ⟨t,rfl⟩ := (show z ∈ range j by rw [u]; exact fun q => l (.inl q))
    exact ⟨t,fun q => l (.inr ((congrArg j q).trans hw)),rfl⟩
  exact model_of_embedding M (a.comp IsEmbedding.subtypeVal) l (dj.comp (subtype_hol _))
    PlaneCovered (punctured_plane w)
end Uniformization.Perron
