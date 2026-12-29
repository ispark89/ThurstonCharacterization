/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothingPatches

@[expose] public section
open Set Filter Topology Metric Surface Surface.Isotopy Surface.FiniteType Thurston
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

/-- Every change between marking charts has a positive local orientation. -/
theorem positive_coordinate_change (v : M.X ≃ₜ N.X)
    (pos : IsOrientationPreservingMarking (M.f.trans v)) (i : M.X) (j : N.X)
    {w : ℂ} (hw : w ∈ (chartAt ℂ i).target)
    (hj : v ((chartAt ℂ i).symm w) ∈ (chartAt ℂ j).source) :
    SameOrientation w id (chartAt ℂ j ∘ v ∘ (chartAt ℂ i).symm) := by
  let a := M.f.toOpenPartialHomeomorph.trans (chartAt ℂ i)
  let b := (M.f.trans v).toOpenPartialHomeomorph.trans (chartAt ℂ j)
  let x := M.f.symm ((chartAt ℂ i).symm w)
  have ex : M.f x = (chartAt ℂ i).symm w := M.f.apply_symm_apply _
  have ax : x ∈ a.source := ⟨trivial,show M.f x ∈ (chartAt ℂ i).source by
    rw [ex]; exact (chartAt ℂ i).map_target hw⟩
  have bx : x ∈ b.source := ⟨trivial,show v (M.f x) ∈ (chartAt ℂ j).source by rwa [ex]⟩
  have ha : OrientedChart a := (marking_iff _).mp M.orientation _ (chart_mem_atlas _ _)
  have hb : OrientedChart b := (marking_iff _).mp pos _ (chart_mem_atlas _ _)
  have ch := oriented_change ha hb ax bx
  have eq : a x = w := by
    change chartAt ℂ i (M.f x) = w
    rw [ex,(chartAt ℂ i).right_inv hw]
  rw [eq] at ch
  refine ch.congr .rfl (Eventually.of_forall fun z => ?_)
  change chartAt ℂ j (v (M.f (M.f.symm ((chartAt ℂ i).symm z)))) = _
  rw [M.f.apply_symm_apply]
  rfl

/-- Regularize one more compact core without losing regularity on the
previous compact set. The old set need not be a submanifold. -/
theorem smooth_one_patch (plane : PlanarDiskSmoothing)
    {u : M.X ≃ₜ N.X} {x : M.X} (D : RoundPatch u x) (v : M.X ≃ₜ N.X)
    (pos : IsOrientationPreservingMarking (M.f.trans v))
    (pair : MapsTo v D.outer (chartAt ℂ (u x)).source)
    {A : Set M.X} (cp : IsCompact A) (reg : ∀ y ∈ A, PositiveC1At v y)
    {U : Set C(M.X,N.X)} (hu : U ∈ 𝓝 v.toContinuousMap) :
    ∃ k : M.X ≃ₜ N.X, k.toContinuousMap ∈ U ∧ ∀ y ∈ D.core ∪ A, PositiveC1At k y := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (u x)
  let e := (a.symm.trans v.toOpenPartialHomeomorph).trans b
  let K := closedBall (a x) D.r
  have hb {w : ℂ} (hw : w ∈ K) : v (a.symm w) ∈ b.source :=
    pair (mem_image_of_mem _ hw)
  have sub : K ⊆ e.source := fun _ hw => ⟨⟨D.inside hw,trivial⟩,hb hw⟩
  have orient : ∀ w ∈ K, SameOrientation w id e :=
    fun _ hw => positive_coordinate_change (M := M) (N := N) v pos x (u x) (D.inside hw) (hb hw)
  let C := a '' (D.outer ∩ A)
  have cC : IsCompact C := (D.compact_outer.inter_right cp.isClosed).image_of_continuousOn
    (a.continuousOn.mono fun _ h => (D.chart_outer h.1).1)
  have csub : C ⊆ K := by
    rintro _ ⟨y,hy,rfl⟩
    exact (D.chart_outer hy.1).2
  have cpr : ∀ z ∈ C, ChartPositive e z := by
    rintro _ ⟨y,hy,rfl⟩
    exact ChartPositive.rechart (u := v) (x := y) (i := y) (j := v y) (i' := x) (j' := u x)
      (reg y hy.2) (mem_chart_source _ _) (mem_chart_source _ _)
      (D.chart_outer hy.1).1 (pair hy.1)
  have nh : v.toContinuousMap.comp ⁻¹' U ∈ 𝓝 (Homeomorph.refl M.X).toContinuousMap :=
    (ContinuousMap.continuous_postcomp _).continuousAt.preimage_mem_nhds hu
  obtain ⟨V,hV,tr⟩ := controlled_transplant a (isCompact_closedBall _ _) D.inside nh
  obtain ⟨f,hf,off,cf⟩ := plane e (a x) D.r D.pos sub orient C cC csub cpr V hV
  obtain ⟨g,hg,on,away⟩ := tr f hf off
  refine ⟨g.trans v,hg,?_⟩
  intro y hy
  by_cases yD : y ∈ D.outer
  · obtain ⟨ys,yw⟩ := D.chart_outer yD
    have fw : f (a y) ∈ K := by
      by_contra h
      exact h ((f.injective (off _ h)).symm ▸ yw)
    have gy : v (g y) ∈ b.source := by rw [on y ys]; exact hb fw
    have cy := cf (a y) (hy.imp (fun h => D.chart_core h) fun q => mem_image_of_mem a ⟨yD,q⟩)
    apply ChartPositive.rechart (u := g.trans v) (i := x) (j := u x) (i' := y)
      (j' := (g.trans v) y) _ ys gy (mem_chart_source _ _) (mem_chart_source _ _)
    apply cy.congr
    filter_upwards [a.open_target.mem_nhds (a.map_source ys)] with w hw
    change b (v (g (a.symm w))) = b (v (a.symm (f w)))
    rw [on _ (a.map_target hw),a.right_inv hw]
  · apply (reg y (hy.resolve_left (fun t => yD (D.in_core t)))).congr
    filter_upwards [D.compact_outer.isClosed.isOpen_compl.mem_nhds yD] with w hw
    exact congrArg v (away _ hw)


variable [CompactSpace S]

/-- A compact-open neighborhood of the change of markings, all of whose
homeomorphisms belong to the specified unmarked class. -/
theorem unmarked_class_neighborhood (M N : MarkedRiemannSurface S P)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g) :
    ∃ V ∈ 𝓝 (M.f.symm.trans N.f).toContinuousMap, ∀ v : M.X ≃ₜ N.X,
      v.toContinuousMap ∈ V →
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap ∅ := by
  obtain ⟨U,hU,st⟩ := marking_stability M ft ∅ finite_empty
  let F (v : C(M.X,N.X)) := N.f.symm.toContinuousMap.comp (v.comp M.f.toContinuousMap)
  have c : Continuous F := (ContinuousMap.continuous_postcomp _).comp
    (ContinuousMap.continuous_precomp _)
  have e : F (M.f.symm.trans N.f).toContinuousMap = (Homeomorph.refl S).toContinuousMap := by
    ext y
    change N.f.symm (N.f (M.f.symm (M.f y))) = y
    rw [N.f.symm_apply_apply,M.f.symm_apply_apply]
  refine ⟨F ⁻¹' U,c.continuousAt.preimage_mem_nhds (by rwa [e]),?_⟩
  intro v hv
  let a := (M.f.trans v).trans N.f.symm
  have iso := (st a hv (by simp)).postcomp N.f
  rw [show N.f.toContinuousMap.comp a.toContinuousMap = (M.f.trans v).toContinuousMap
    from ContinuousMap.ext fun y => N.f.apply_symm_apply (v (M.f y))] at iso
  exact iso

/-- In the compact-open topology the unmarked class admits arbitrarily
close positive C¹ representatives, given the local planar disk theorem.
At each step the induction hypothesis is applied in a smaller open set
that keeps the next chart pair valid. -/
theorem approximate_of_planar_disk_smoothing (M N : MarkedRiemannSurface S P)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (plane : PlanarDiskSmoothing) {W : Set C(M.X,N.X)}
    (hw : W ∈ 𝓝 (M.f.symm.trans N.f).toContinuousMap) :
    ∃ v : M.X ≃ₜ N.X, v.toContinuousMap ∈ W ∧ PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap ∅ := by
  classical
  let u := M.f.symm.trans N.f
  let : CompactSpace M.X := M.f.compactSpace
  let D (x : M.X) := Classical.choice (RoundPatch.exists_at u x)
  obtain ⟨V,hv,iso⟩ := unmarked_class_neighborhood M N ft
  have build (F : Finset M.X) (U : Set C(M.X,N.X)) (hu : U ∈ 𝓝 u.toContinuousMap) :
      ∃ v : M.X ≃ₜ N.X, v.toContinuousMap ∈ U ∧
        ∀ y ∈ ⋃ i ∈ F, (D i).core, PositiveC1At v y := by
    induction F using Finset.induction_on generalizing U with
    | empty => exact ⟨u,mem_of_mem_nhds hu,by simp⟩
    | @insert x F _ ih =>
      obtain ⟨B,bu,op,hb⟩ := mem_nhds_iff.mp hu
      have pair : ∀ᶠ w : C(M.X,N.X) in 𝓝 u.toContinuousMap,
          MapsTo w (D x).outer (chartAt ℂ (u x)).source :=
        ContinuousMap.eventually_mapsTo (D x).compact_outer
          (chartAt ℂ (u x)).open_source (D x).partner
      obtain ⟨v,⟨⟨vb,vv⟩,valid⟩,reg⟩ :=
        ih _ (inter_mem (inter_mem (op.mem_nhds hb) hv) pair)
      have pos := Teichmuller.Hubbard.orientation_of_isotopic (iso v vv) N.orientation
      have cp : IsCompact (⋃ i ∈ F, (D i).core) :=
        F.finite_toSet.isCompact_biUnion fun i _ => (D i).compact_core
      rw [Finset.set_biUnion_insert]
      exact smooth_one_patch (M := M) (N := N) plane (D x) v pos valid cp reg
        (mem_of_superset (op.mem_nhds vb) bu)
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun i => interior (D i).core) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,(D x).center⟩)
  obtain ⟨v,⟨vw,vv⟩,reg⟩ := build F _ (inter_mem hw hv)
  refine ⟨v,vw,fun y => reg y ?_,iso v vv⟩
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hF (mem_univ y))
  exact mem_iUnion₂.mpr ⟨i,hi,interior_subset hy⟩

/-- All surface, marking and isotopy inputs are discharged here. The
remaining premise only involves local maps between subsets of ℂ. -/
theorem relative_smoothing_of_planar (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (plane : PlanarDiskSmoothing) :
    ∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P := by
  obtain ⟨u,_,c,iso⟩ := approximate_of_planar_disk_smoothing M N ft plane univ_mem
  exact relative_smoothing fin ft u c iso

theorem initial_qc_of_planar (M N : MarkedRiemannSurface S P) (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (plane : PlanarDiskSmoothing) : ∃ K : ℝ, RepresentsQC M N K := by
  obtain ⟨u,c,iso⟩ := relative_smoothing_of_planar M N fin ft plane
  exact initial_qc_of_positiveC1 u c iso

end Teichmuller.Gardiner
end
