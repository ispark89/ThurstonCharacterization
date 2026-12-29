/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.PlaneDeck
public import Foundations.Quasiconformal.Rings.RingArea
public import Foundations.Quasiconformal.Tensor.SurfaceBeltrami
public import Foundations.TeichmullerSpaces.Extremal.AscoliExtremal
public import Foundations.HyperbolicSurfaces.CoveringLines
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Foundations.RiemannSurfaces.Uniformization
public import TeichmullerSpace.Forget
public import Foundations.TeichmullerSpaces.Gardiner.RelativeLimit

@[expose] public section
/-! # Equicontinuity for compact surfaces with a bounded planar cover

Lift a representative on a source coordinate disk to a holomorphic
cover of the target by the unit disk. The lift satisfies the same
ring bound, since target cylinders lift holomorphically using local
inverses of the covering. Bounded planar area gives a common modulus
of continuity. Compactness of the target permits the center of every
lift to be chosen in one compact subset of the covering disk. -/
open Surface Surface.FiniteType Quasiconformal.Rings Set Filter Topology Function
open scoped Manifold ContDiff Uniformity
noncomputable section
namespace Quasiconformal.Rings

open Surface.Collar.Holonomy

/-- The lifts of a compact target under an open surjection can be
chosen from a single compact subset of a locally compact domain. -/
theorem compact_lifts_of_open_surj {E Z : Type} [TopologicalSpace E]
    [LocallyCompactSpace E] [TopologicalSpace Z] [CompactSpace Z]
    {p : E → Z} (op : IsOpenMap p) (surj : Surjective p) :
    ∃ L : Set E, IsCompact L ∧ ∀ z : Z, ∃ e ∈ L, p e = z := by
  classical
  choose L cp nh using fun e : E => exists_compact_mem_nhds e
  let U : E → Set Z := fun e => p '' interior (L e)
  have ou (e : E) : IsOpen (U e) := op _ isOpen_interior
  have cov : (univ : Set Z) ⊆ ⋃ e, U e := by
    intro z _
    obtain ⟨e,rfl⟩ := surj z
    exact mem_iUnion.mpr ⟨e,mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr (nh e))⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ou cov
  refine ⟨⋃ e ∈ F, L e,F.isCompact_biUnion (fun e _ => cp e),?_⟩
  intro z
  obtain ⟨e,he⟩ := mem_iUnion.mp (hF (mem_univ z))
  obtain ⟨hf,v,hv,rfl⟩ := mem_iUnion.mp he
  exact ⟨v,mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hf,interior_subset hv⟩⟩,rfl⟩

section
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Z]

omit [T2Space X] [T2Space Z] in
/-- Ring distortion survives passage to the local covering lift of
the image of a source chart. The target cover need not have finite
fibers. -/
theorem ring_of_open_cover_lift {Ω : Set ℂ} (opΩ : IsOpen Ω) {T : ℂ → Z}
    (cov : IsCoveringMap (Ω.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T Ω)
    {u : X ≃ₜ Z} {K : ℝ} (q : RingQC K u)
    (x : X) {D : Set ℂ} (sub : D ⊆ (chartAt ℂ x).target)
    {v : ℂ → ℂ} (cv : ContinuousOn v D) (mv : MapsTo v D Ω)
    (lift : ∀ w ∈ D, T (v w) = u ((chartAt ℂ x).symm w)) :
    RingOn K D v ∧ InjOn v D := by
  let a := chartAt ℂ x
  have ip : InjOn v D := by
    intro w hw z hz e
    have same := congrArg T e
    rw [lift w hw,lift z hz] at same
    exact a.symm.injOn (sub hw) (sub hz) (u.injective same)
  refine ⟨⟨q.1,?_⟩,ip⟩
  intro A inc
  obtain ⟨B,rb,mb⟩ := patch_cylinder ((Quasiconformal.Tensor.localParam x).hol.mono sub)
    (a.symm.injOn.mono sub) A inc
  obtain ⟨C,rc,lo,hi⟩ := q.2 B
  let b := a ∘ u.symm
  have repr (z : ℂ) (hz : z ∈ strip C.h) : ∃ w ∈ A.region, C.g z = u (a.symm w) := by
    have h : C.g z ∈ C.region := ⟨z,hz,rfl⟩
    rw [rc,rb,image_image] at h
    obtain ⟨w,hw,e⟩ := h
    exact ⟨w,hw,e.symm⟩
  have base (w : ℂ) (hw : w ∈ D) : b (u (a.symm w)) = w := by
    simp only [b,Function.comp_apply,Homeomorph.symm_apply_apply,a.right_inv (sub hw)]
  have maps : MapsTo (b ∘ C.g) (strip C.h) D := by
    intro z hz
    obtain ⟨w,hw,e⟩ := repr z hz
    change b (C.g z) ∈ D
    rw [e,base w (inc hw)]
    exact inc hw
  have bs : MapsTo (u.symm ∘ C.g) (strip C.h) a.source := by
    intro z hz
    obtain ⟨w,hw,e⟩ := repr z hz
    change u.symm (C.g z) ∈ a.source
    rw [e,u.symm_apply_apply]
    exact a.map_target (sub (inc hw))
  let F := v ∘ b ∘ C.g
  have cF : ContinuousOn F (strip C.h) :=
    cv.comp (a.continuousOn.comp (u.symm.continuous.comp_continuousOn C.hol.continuousOn) bs) maps
  have mF : MapsTo F (strip C.h) Ω := mv.comp maps
  have eF (z : ℂ) (hz : z ∈ strip C.h) : T (F z) = C.g z := by
    obtain ⟨w,hw,e⟩ := repr z hz
    change T (v (b (C.g z))) = C.g z
    rw [e,base w (inc hw),lift w (inc hw)]
  have hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (strip C.h) :=
    open_cover_holomorphic_lift opΩ cov hol (isOpen_lt Complex.continuous_im.abs continuous_const)
      cF mF (C.hol.congr (fun z hz => eF z hz))
  let E : Cylinder (∅ : Set ℂ) := {
    h := C.h
    c := C.c
    hpos := C.hpos
    cpos := C.cpos
    g := F
    hol := hF
    avoids := fun _ _ => notMem_empty _
    embedded := by
      intro z hz w hw
      rw [← C.embedded z hz w hw]
      exact ⟨fun e => (eF z hz).symm.trans ((congrArg T e).trans (eF w hw)),
        fun e => congrArg (v ∘ b) e⟩ }
  have eE : E.region = v '' A.region := by
    change F '' strip C.h = v '' A.region
    rw [image_comp,image_comp]
    change v '' (b '' C.region) = _
    rw [rc,rb,image_image,image_image]
    rw [image_image]
    exact image_congr (fun w hw => congrArg v (base w (inc hw)))
  rw [mb] at lo hi
  exact ⟨E,eE,lo,hi⟩

omit [T2Space X] [T2Space Z] in
/-- Every continuous injective map of a source coordinate disk
lifts to the open plane cover, with arbitrary center lift. -/
theorem open_cover_lift_chart {Ω : Set ℂ} (opΩ : IsOpen Ω) {T : ℂ → Z}
    (cov : IsCoveringMap (Ω.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T Ω)
    {u : X ≃ₜ Z} {K : ℝ} (q : RingQC K u) (x : X)
    {r : ℝ} (rp : 0 < r)
    (sub : Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    {w : ℂ} (hw : w ∈ Ω) (eq : T w = u x) :
    ∃ v : ℂ → ℂ,
      RingOn K (Metric.ball (chartAt ℂ x x) r) v ∧
      ContinuousOn v (Metric.ball (chartAt ℂ x x) r) ∧
      InjOn v (Metric.ball (chartAt ℂ x x) r) ∧
      MapsTo v (Metric.ball (chartAt ℂ x x) r) Ω ∧
      v (chartAt ℂ x x) = w ∧
      ∀ z ∈ Metric.ball (chartAt ℂ x x) r, T (v z) = u ((chartAt ℂ x).symm z) := by
  classical
  let a := chartAt ℂ x
  let D := Metric.ball (a x) r
  let z₀ : D := ⟨a x,Metric.mem_ball_self rp⟩
  let : ContractibleSpace D := (convex_ball (a x) r).contractibleSpace ⟨a x,z₀.property⟩
  let := (show IsOpen D from Metric.isOpen_ball).locallyPathConnectedSpace
  let f : C(D,Z) := ⟨fun z => u (a.symm z),u.continuous.comp
    (a.symm.continuousOn.mono sub).domRestrict⟩
  have e₀ : (Ω.domRestrict T) ⟨w,hw⟩ = f z₀ := by
    change T w = u (a.symm (a x))
    rw [a.left_inv (mem_chart_source _ _),eq]
  obtain ⟨F,⟨start,key⟩,_⟩ := cov.existsUnique_continuousMap_lifts f z₀ ⟨w,hw⟩ e₀
  let v : ℂ → ℂ := fun z => if hz : z ∈ D then (F ⟨z,hz⟩).val else 0
  have ev (z : ℂ) (hz : z ∈ D) : v z = (F ⟨z,hz⟩).val := dite_eq_left hz
  have cv : ContinuousOn v D := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtypeVal.comp F.continuous).congr (fun z => (ev z z.property).symm))
  have mv : MapsTo v D Ω := fun z hz => (ev z hz).symm ▸ (F ⟨z,hz⟩).property
  have lf (z : ℂ) (hz : z ∈ D) : T (v z) = u (a.symm z) :=
    (congrArg T (ev z hz)).trans (congrFun key ⟨z,hz⟩)
  obtain ⟨rg,ip⟩ := ring_of_open_cover_lift opΩ cov hol q x sub cv mv lf
  exact ⟨v,rg,cv,ip,mv,(ev _ z₀.property).trans (congrArg Subtype.val start),lf⟩


omit [T2Space Z] in
theorem disk_cover_holomorphic_lift {T : ℂ → Z}
    (cov : IsCoveringMap (disk.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T disk)
    {D : Set ℂ} (op : IsOpen D) {f : ℂ → ℂ}
    (cf : ContinuousOn f D) (mf : MapsTo f D disk)
    (comp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (T ∘ f) D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D :=
  open_cover_holomorphic_lift Metric.isOpen_ball cov hol op cf mf comp

omit [T2Space X] [T2Space Z] in
theorem ring_of_disk_cover_lift {T : ℂ → Z}
    (cov : IsCoveringMap (disk.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T disk)
    {u : X ≃ₜ Z} {K : ℝ} (q : RingQC K u)
    (x : X) {D : Set ℂ} (sub : D ⊆ (chartAt ℂ x).target)
    {v : ℂ → ℂ} (cv : ContinuousOn v D) (mv : MapsTo v D disk)
    (lift : ∀ w ∈ D, T (v w) = u ((chartAt ℂ x).symm w)) :
    RingOn K D v ∧ InjOn v D :=
  ring_of_open_cover_lift Metric.isOpen_ball cov hol q x sub cv mv lift

omit [T2Space X] [T2Space Z] in
theorem disk_cover_lift_chart {T : ℂ → Z}
    (cov : IsCoveringMap (disk.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T disk)
    {u : X ≃ₜ Z} {K : ℝ} (q : RingQC K u) (x : X)
    {r : ℝ} (rp : 0 < r)
    (sub : Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    {w : ℂ} (hw : w ∈ disk) (eq : T w = u x) :
    ∃ v : ℂ → ℂ,
      RingOn K (Metric.ball (chartAt ℂ x x) r) v ∧
      ContinuousOn v (Metric.ball (chartAt ℂ x x) r) ∧
      InjOn v (Metric.ball (chartAt ℂ x x) r) ∧
      MapsTo v (Metric.ball (chartAt ℂ x x) r) disk ∧
      v (chartAt ℂ x x) = w ∧
      ∀ z ∈ Metric.ball (chartAt ℂ x x) r, T (v z) = u ((chartAt ℂ x).symm z) :=
  open_cover_lift_chart Metric.isOpen_ball cov hol q x rp sub hw eq

omit [T2Space X] in
/-- A uniform distortion bound gives equicontinuity for maps into a compact
Riemann surface with a holomorphic disk cover. No marking or extremizer is
needed. The target uniformity is the canonical compact Hausdorff one. -/
theorem ringQC_equicontinuous_of_disk_cover [CompactSpace Z] {ι : Type}
    {T : ℂ → Z} (cov : IsCoveringMap (disk.domRestrict T))
    (surj : Surjective (disk.domRestrict T))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T disk)
    {K : ℝ} (one : 1 ≤ K) (g : ι → X ≃ₜ Z) (q : ∀ i, RingQC K (g i)) :
    letI : UniformSpace Z := uniformSpaceOfCompactR1
    Equicontinuous (fun i (x : X) => g i x) := by
  let : UniformSpace Z := uniformSpaceOfCompactR1
  let : LocallyCompactSpace disk := (show IsOpen disk from Metric.isOpen_ball).locallyCompactSpace
  obtain ⟨L,cp,onto⟩ := compact_lifts_of_open_surj cov.isOpenMap surj
  let S := Subtype.val '' L
  have cS : IsCompact S := cp.image continuous_subtypeVal
  have sd : S ⊆ disk := by
    rintro _ ⟨w,hw,rfl⟩
    exact w.property
  obtain ⟨η,ηp,inc⟩ := cS.exists_cthickening_subset_open
    (show IsOpen disk from Metric.isOpen_ball) sd
  let R := Metric.cthickening η S
  have cR : IsCompact R := cS.cthickening
  have ucont := cR.uniformContinuousOn_of_continuous (hol.continuousOn.mono inc)
  intro x U hU
  obtain ⟨ε,ep,ctrl⟩ := (Metric.uniformity_basis_dist.uniformContinuousOn_iff
    (𝓤 Z).basis_sets).mp ucont U hU
  let a := chartAt ℂ x
  obtain ⟨r,rp,rinc⟩ := Metric.mem_nhds_iff.mp
    (a.open_target.mem_nhds (a.map_source (mem_chart_source ℂ x)))
  obtain ⟨δ,δp,sub,bd⟩ := bounded_ring_modulus one (D := Metric.ball (a x) r)
    Metric.isOpen_ball (Metric.mem_ball_self rp) (lt_min ηp ep)
  filter_upwards [a.open_source.eventually_mem (mem_chart_source ℂ x),
    (a.continuousAt (mem_chart_source ℂ x)).eventually (Metric.ball_mem_nhds (a x) δp)]
    with y ys yd
  intro i
  obtain ⟨w,wl,eq⟩ := onto (g i x)
  obtain ⟨v,rv,cv,iv,mv,center,lf⟩ := disk_cover_lift_chart cov hol (q i) x rp rinc w.property eq
  have close := bd v rv cv iv mv _ yd
  have wS : w.val ∈ S := mem_image_of_mem _ wl
  have vR : v (a y) ∈ R := Metric.mem_cthickening_of_dist_le _ _ _ _ wS
    (by rw [← center]; exact (close.trans_le (min_le_left _ _)).le)
  have wR : w.val ∈ R := Metric.self_subset_cthickening _ wS
  have near : dist w.val (v (a y)) < ε := by
    rw [← center,dist_comm]
    exact close.trans_le (min_le_right _ _)
  have e := ctrl w.val wR (v (a y)) vR near
  change T w.val = g i x at eq
  rw [eq,lf _ (sub yd),a.left_inv ys] at e
  exact e

omit [T2Space X] in
/-- The existing upper-half-plane cover provides the required bounded cover
via the Cayley transform. -/
theorem ringQC_equicontinuous_of_hyperbolic_cover [CompactSpace Z] {ι : Type}
    (C : Surface.Collar.Cover Z) {K : ℝ} (one : 1 ≤ K)
    (g : ι → X ≃ₜ Z) (q : ∀ i, RingQC K (g i)) :
    letI : UniformSpace Z := uniformSpaceOfCompactR1
    Equicontinuous (fun i (x : X) => g i x) := by
  open Surface.Collar.Polar in
  have ha : Complex.I ∈ Surface.Collar.halfPlane := by simp [Surface.Collar.halfPlane]
  obtain ⟨cov,hol⟩ := Surface.LiftLines.centered C ha
  apply ringQC_equicontinuous_of_disk_cover cov _ hol one g q
  intro z
  obtain ⟨w,hw,eq⟩ := C.onto z
  refine ⟨⟨Surface.Collar.Polar.cay Complex.I w,
    inside.mpr (Surface.Collar.Polar.cay_disk ha hw)⟩,?_⟩
  change C.proj (Surface.Collar.Polar.uncay Complex.I (Surface.Collar.Polar.cay Complex.I w)) = z
  rw [Surface.Collar.Polar.uncay_cay ha hw,eq]

end

end Quasiconformal.Rings

namespace Teichmuller.Gardiner
open Teichmuller.Extremal Quasiconformal.Rings Surface.Collar Surface.Isotopy
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P} {K : ℝ}

/-- Equicontinuity of the actual representative sublevel for a target with
a holomorphic half-plane cover. -/
theorem equiRepresentatives_of_hyperbolic_cover (C : Cover N.X) (one : 1 ≤ K) :
    EquiRepresentatives M N K := by
  classical
  let := N.f.compactSpace
  let : UniformSpace N.X := uniformSpaceOfCompactR1
  choose g eq qc orient iso using fun i : Representatives M N K => i.property
  have H := ringQC_equicontinuous_of_hyperbolic_cover C one g qc
  change Equicontinuous (fun i : Representatives M N K => ⇑i.val)
  have e : (fun i : Representatives M N K => ⇑i.val) = (fun i x => g i x) := by
    funext i x
    exact (congrArg (fun f : C(M.X,N.X) => f x) (eq i)).symm
  rw [e]
  exact H

/-- The compactification of genus at least two is hyperbolic, irrespective
of its finite marked set. Use the existing uniformization of the closed
surface, not a uniformity on the open punctured surface. -/
theorem equiRepresentatives_of_negative_closed (neg : Negative S ∅) (one : 1 ≤ K) :
    EquiRepresentatives M N K := by
  obtain ⟨A,hol,⟨C⟩⟩ := External.hyperbolic_uniformization finite_empty neg (N.remark ∅)
  let e : A.X ≃ₜ N.X :=
    (A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))).trans N.f
  have de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := hol
  let D : Cover N.X := {
    proj := e ∘ C.proj
    covering := C.covering.homeomorph_comp e
    onto := by
      intro x
      obtain ⟨z,hz,eq⟩ := C.onto (e.symm x)
      exact ⟨z,hz,(congrArg e eq).trans (e.apply_symm_apply _)⟩
    holomorphic := de.comp_mdifferentiableOn C.holomorphic }
  exact equiRepresentatives_of_hyperbolic_cover D one

/-- For hyperbolic compactification both Arzelà–Ascoli equicontinuity
inputs now follow from the same distortion bound. Only the independent
relative isotopy neighborhood remains to be proved for attainment. -/
theorem minimum_solution_of_negative_closed (neg : Negative S ∅)
    (H : IdentityIsotopyNeighborhood S P) (ex : RepresentsQC M N K) :
    ∃ a : MarkedSolution M N, a.Extremal := by
  have one : 1 ≤ K := by
    obtain ⟨g,q,_,_⟩ := ex
    exact q.1
  exact minimum_solution_of_identity_neighborhood H ex
    (equiRepresentatives_of_negative_closed neg one)
    (equiRepresentatives_of_negative_closed neg one)

end Teichmuller.Gardiner
end
