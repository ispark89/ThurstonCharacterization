/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PoincarePairing

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner

/-- A local trivialization of the covering in target-plane coordinates
gives a countable family of analytic inverse branches. The proof uses the
actual topological covering, not discreteness assumptions on a group. -/
theorem inverse_sheets_of_covering {Y : Type} [TopologicalSpace Y]
    {D V : Set ℂ} (p : D → Y) (cov : IsCoveringMap p)
    (a : ℂ → Y) (b : ℂ → ℂ) (op : IsOpen V) (ac : ContinuousOn a V)
    (hb : ∀ y ∈ V, ∀ z : D, p z = a y → b z = y)
    (hol : ∀ y ∈ V, ∀ z : D, p z = a y → AnalyticAt ℂ b z)
    (x : ℂ) (hx : x ∈ V) :
    ∃ (U : Set ℂ) (ι : Type) (_ : Countable ι) (B : InverseSheets ι U D),
      x ∈ U ∧ U ⊆ V ∧
      (∀ i y (_hy : y ∈ U), ∃ h : B.branch i y ∈ D, p ⟨B.branch i y,h⟩ = a y) ∧
      (∀ z : D, ∀ y ∈ U, p z = a y → ∃ i, B.branch i y = z.val) := by
  classical
  let I := p ⁻¹' {a x}
  obtain ⟨disc,W,hxW,oW,_,H,hH⟩ := cov (a x)
  let : DiscreteTopology I := disc
  let : Countable I := countable_of_Lindelof_of_discrete
  let U := V ∩ a ⁻¹' W
  have oU : IsOpen U := ac.isOpen_inter_preimage op oW
  have hxU : x ∈ U := ⟨hx,hxW⟩
  let lift (i : I) (y : U) : D :=
    (H.symm (⟨a y.val,y.property.2⟩,i)).val
  have lproj (i : I) (y : U) : p (lift i y) = a y.val := by
    have h := hH (H.symm (⟨a y.val,y.property.2⟩,i))
    rw [H.apply_symm_apply] at h
    exact h.symm
  let g (i : I) (y : ℂ) : ℂ := if hy : y ∈ U then (lift i ⟨y,hy⟩).val else 0
  have gg (i : I) {y : ℂ} (hy : y ∈ U) : g i y = (lift i ⟨y,hy⟩).val := dite_eq_left hy
  have gm (i : I) : MapsTo (g i) U D := by
    intro y hy
    rw [gg i hy]
    exact (lift i ⟨y,hy⟩).property
  have gp (i : I) {y : ℂ} (hy : y ∈ U) : p ⟨g i y,gm i hy⟩ = a y := by
    have e : (⟨g i y,gm i hy⟩ : D) = lift i ⟨y,hy⟩ := Subtype.ext (gg i hy)
    rw [e]
    exact lproj i ⟨y,hy⟩
  have bi (i : I) {y : ℂ} (hy : y ∈ U) : b (g i y) = y := hb y hy.1 ⟨_,gm i hy⟩ (gp i hy)
  have gc (i : I) : ContinuousOn (g i) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have ca : Continuous (fun y : U => a y.val) :=
      (ac.mono inter_subset_left).domRestrict
    have c : Continuous (fun y : U => (⟨a y.val,y.property.2⟩ : W)) :=
      ca.subtype_mk _
    have cl : Continuous (lift i) :=
      continuous_subtypeVal.comp (H.symm.continuous.comp (c.prodMk continuous_const))
    exact (continuous_subtypeVal.comp cl).congr (fun y => (gg i y.property).symm)
  have gh (i : I) : DifferentiableOn ℂ (g i) U := by
    intro y hy
    have e : b ∘ g i =ᶠ[𝓝 y] id := (oU.eventually_mem hy).mono (fun _ h => bi i h)
    have ga : AnalyticAt ℂ (g i) y := by
      apply Thurston.analyticAt_lift (g := b)
        ((oU.eventually_mem hy).mono (fun _ h => (gc i).continuousAt (oU.mem_nhds h)))
        (hol y hy.1 ⟨_,gm i hy⟩ (gp i hy)) (analyticAt_id.congr e.symm)
      filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv ne
      exact fun eq => ne (hv.symm.trans (eq.trans (bi i hy)))
    exact ga.differentiableAt.differentiableWithinAt
  have gij (i j : I) {y v : ℂ} (hy : y ∈ U) (hv : v ∈ U)
      (e : g i y = g j v) : i = j := by
    have eq : lift i ⟨y,hy⟩ = lift j ⟨v,hv⟩ :=
      Subtype.ext ((gg i hy).symm.trans (e.trans (gg j hv)))
    have eq' : H.symm (⟨a y,hy.2⟩,i) = H.symm (⟨a v,hv.2⟩,j) := Subtype.ext eq
    exact congrArg Prod.snd (H.symm.injective eq')
  let B : InverseSheets I U D := ⟨g,oU,gh,
    fun i y hy v hv e => (bi i hy).symm.trans ((congrArg b e).trans (bi i hv)),
    gm,fun i j ne => Set.disjoint_left.mpr (by
      rintro _ ⟨y,hy,rfl⟩ ⟨v,hv,e⟩
      exact ne (gij i j hy hv e.symm))⟩
  refine ⟨U,I,inferInstance,B,hxU,inter_subset_left,fun i y hy => ⟨gm i hy,gp i hy⟩,?_⟩
  intro z y hy eq
  have hz : p z ∈ W := eq.symm ▸ hy.2
  let t : p ⁻¹' W := ⟨z,hz⟩
  refine ⟨(H t).2,?_⟩
  have e : (H t).1 = ⟨a y,hy.2⟩ := Subtype.ext ((hH t).trans eq)
  change g (H t).2 y = _
  rw [gg _ hy]
  change ((H.symm (⟨a y,hy.2⟩,(H t).2)).val).val = _
  rw [← e,Prod.eta,H.symm_apply_apply]


attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic

open Quasiconformal.Tensor
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

def regularTarget (_H : HyperbolicMotionData M) (e : Coordinate M.X) := e.val.target ∩ e.val.symm ⁻¹' (M.f '' P)ᶜ

theorem regularTarget_open (fin : P.Finite) (e : Coordinate M.X) :
    IsOpen (H.regularTarget e) :=
  e.val.continuousOn_symm.isOpen_inter_preimage e.val.open_target
    (fin.image M.f).isClosed.isOpen_compl

def projection := uniformizedProjection H.model M H.cover

theorem projection_holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H.projection Collar.halfPlane :=
  H.conformal.comp_mdifferentiableOn H.cover.holomorphic

theorem projection_regular (z : ℂ) : H.projection z ∉ M.f '' P := by
  rintro ⟨s,hs,eq⟩
  apply (H.model.mark (H.cover.proj z)).property
  have h : s = (H.model.mark (H.cover.proj z)).val := M.f.injective eq
  rw [← h]
  exact hs

/-- Every regular target coordinate admits a cover by evenly covered
neighborhoods with actual holomorphic inverse branches. -/
theorem coordinate_sheets (fin : P.Finite) (e : Coordinate M.X)
    (x : ℂ) (hx : x ∈ H.regularTarget e) :
    ∃ (U : Set ℂ) (ι : Type) (_ : Countable ι) (B : InverseSheets ι U Collar.halfPlane),
      x ∈ U ∧ U ⊆ H.regularTarget e ∧
      (∀ i, EqOn (H.projection ∘ B.branch i) e.val.symm U) ∧
      (∀ z ∈ Collar.halfPlane, ∀ y ∈ U, H.projection z = e.val.symm y →
        ∃ i, B.branch i y = z) := by
  classical
  let V := H.regularTarget e
  have oV := H.regularTarget_open fin e
  have nm (y : V) : M.f.symm (e.val.symm y.val) ∉ P := by
    intro h
    exact y.property.2 ⟨_,h,M.f.apply_symm_apply _⟩
  let a (y : ℂ) : H.model.X :=
    if hy : y ∈ V then H.model.mark.symm ⟨M.f.symm (e.val.symm y),nm ⟨y,hy⟩⟩
    else H.cover.proj 0
  have ar (y : V) : a y.val = H.model.mark.symm ⟨M.f.symm (e.val.symm y.val),nm y⟩ := dite_eq_left y.property
  have ac : ContinuousOn a V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have c : Continuous (fun y : V => e.val.symm y.val) :=
      (e.val.continuousOn_symm.mono inter_subset_left).domRestrict
    exact (H.model.mark.symm.continuous.comp
      ((M.f.symm.continuous.comp c).subtype_mk nm)).congr (fun y => (ar y).symm)
  let p := fun z : Collar.halfPlane => H.cover.proj z.val
  have eq (y : ℂ) (hy : y ∈ V) (z : Collar.halfPlane) :
      p z = a y ↔ H.projection z.val = e.val.symm y := by
    have er : M.f (H.model.mark (a y)).val = e.val.symm y := by
      rw [ar ⟨y,hy⟩,Homeomorph.apply_symm_apply,M.f.apply_symm_apply]
    change H.cover.proj z.val = a y ↔ M.f (H.model.mark (H.cover.proj z.val)).val = _
    rw [← er]
    constructor
    · intro h
      rw [h]
    · intro h
      exact H.model.mark.injective (Subtype.ext (M.f.injective h))
  let b := e.val ∘ H.projection
  have br (y : ℂ) (hy : y ∈ V) (z : Collar.halfPlane) (h : p z = a y) : b z.val = y := by
    change e.val (H.projection z.val) = y
    rw [(eq y hy z).mp h,e.val.right_inv hy.1]
  have bh (y : ℂ) (hy : y ∈ V) (z : Collar.halfPlane) (h : p z = a y) : AnalyticAt ℂ b z.val := by
    let : IsManifold 𝓘(ℂ) 1 M.X := IsManifold.of_le (n := ω) le_top
    have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
    have hs : H.projection z.val ∈ e.val.source := (eq y hy z).mp h ▸ e.val.map_target hy.1
    have dh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H.projection z.val :=
      H.projection_holomorphic.mdifferentiableAt (op.mem_nhds z.property)
    apply Thurston.analyticAt_of_eventually_diff
    filter_upwards [op.eventually_mem z.property,dh.continuousAt (e.val.open_source.eventually_mem hs)]
      with v hv hs'
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hs').comp v
      (H.projection_holomorphic.mdifferentiableAt (op.mem_nhds hv)))
  obtain ⟨U,ι,c,B,hxU,sub,comm,onto⟩ := inverse_sheets_of_covering p H.cover.covering a b oV ac br bh x hx
  refine ⟨U,ι,c,B,hxU,sub,?_,?_⟩
  · intro i y hy
    obtain ⟨hz,h⟩ := comm i y hy
    exact (eq y (sub hy) ⟨_,hz⟩).mp h
  · intro z hz y hy h
    exact onto ⟨z,hz⟩ y hy ((eq y (sub hy) ⟨z,hz⟩).mpr h)

theorem coordinate_lifted_eq (e : Coordinate M.X) {U : Set ℂ} {ι : Type}
    (B : InverseSheets ι U Collar.halfPlane)
    (comm : ∀ i, EqOn (H.projection ∘ B.branch i) e.val.symm U)
    (onto : ∀ z ∈ Collar.halfPlane, ∀ y ∈ U, H.projection z = e.val.symm y → ∃ i, B.branch i y = z)
    {E : Set ℂ} (sub : E ⊆ U) :
    B.lifted E = Collar.halfPlane ∩ H.projection ⁻¹' (e.val.symm '' E) := by
  ext z
  constructor
  · rintro hz
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hz
    exact ⟨B.maps i (sub hy),⟨y,hy,(comm i (sub hy)).symm⟩⟩
  · rintro ⟨hz,y,hy,e⟩
    obtain ⟨i,hi⟩ := onto z hz y (sub hy) e.symm
    exact mem_iUnion.mpr ⟨i,y,hy,hi⟩

end HyperbolicMotionData
end Teichmuller.Gardiner
end
