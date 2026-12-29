/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinComponents
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
/-! # The universal covering of a topological surface

Use based path classes. The topology on them is final for the canonical
lifts from simply connected locally path connected test spaces. Over a
simply connected open set the sheet coordinate is locally constant on
every such test space. This gives the covering charts. -/
open Set Function Topology Surface
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
namespace Universal

variable {X : Type} [TopologicalSpace X] (x : X)

structure Space where
  pt : X
  path : Path.Homotopic.Quotient x pt

variable {x} {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]

def leg (f : C(Y,X)) (b y : Y) : Path.Homotopic.Quotient (f b) (f y) :=
  .mk ((PathConnectedSpace.somePath b y).map f.continuous)

private theorem leg_eq (f : C(Y,X)) {b y : Y} (p : Path b y) :
    leg f b y = .mk (p.map f.continuous) :=
  congrArg (fun q : Path.Homotopic.Quotient b y => q.map f)
    (Subsingleton.elim (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b y)) (Path.Homotopic.Quotient.mk p))

private theorem leg_self (f : C(Y,X)) (b : Y) : leg f b b = .refl (f b) :=
  leg_eq f (Path.refl b)

private theorem leg_trans (f : C(Y,X)) (a b c : Y) :
    (leg f a b).trans (leg f b c) = leg f a c := by
  let p := PathConnectedSpace.somePath a b
  let q := PathConnectedSpace.somePath b c
  rw [leg_eq f (p.trans q), Path.map_trans]
  rfl

def lift (f : C(Y,X)) (b : Y) (q : Path.Homotopic.Quotient x (f b))
    (y : Y) : Space x := ⟨f y, q.trans (leg f b y)⟩

instance (x : X) : TopologicalSpace (Space x) where
  IsOpen A := ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (f : C(Y,X)) (b : Y) (q : Path.Homotopic.Quotient x (f b)),
    IsOpen (lift f b q ⁻¹' A)
  isOpen_univ := by intros; exact isOpen_univ
  isOpen_inter := by
    intro A B hA hB Y _ _ _ f b q
    exact (hA Y f b q).inter (hB Y f b q)
  isOpen_sUnion := by
    intro A hA Y _ _ _ f b q
    rw [preimage_sUnion]
    exact isOpen_biUnion (fun s hs => hA s hs Y f b q)

private theorem cont_lift [LocallyPathConnectedSpace Y] (f : C(Y,X)) (b : Y)
    (q : Path.Homotopic.Quotient x (f b)) : Continuous (lift f b q) :=
  continuous_def.mpr (fun _ hA => hA Y f b q)

theorem continuous (x : X) : Continuous (Space.pt (x := x)) := by
  apply continuous_def.mpr
  intro A hA Y _ _ _ f b q
  exact hA.preimage f.continuous

abbrev incl (U : Set X) : C(U,X) := ⟨Subtype.val, continuous_subtypeVal⟩

def sheet {U : Set X} [SimplyConnectedSpace U] (u : U)
    (z : ↥(Space.pt (x := x) ⁻¹' U)) : Path.Homotopic.Quotient x u.val :=
  z.val.path.trans (leg (incl U) ⟨z.val.pt,z.property⟩ u)

private theorem sheet_cont {U : Set X} [SimplyConnectedSpace U] (op : IsOpen U) (u : U)
    [TopologicalSpace (Path.Homotopic.Quotient x u.val)] :
    Continuous (sheet (x := x) u) := by
  apply continuous_def.mpr
  intro A _
  apply ((op.preimage (continuous x)).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen).mpr
  intro Y _ _ _ f b q
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨⟨_,h⟩,hy,rfl⟩
  have fy : f y ∈ U := h
  let V := f ⁻¹' U
  refine Filter.mem_of_superset (((op.preimage f.continuous).pathComponentIn y).mem_nhds
    (mem_pathComponentIn_self (F := V) fy)) ?_
  intro z hz
  have j : JoinedIn V y z := hz
  have fz : f z ∈ U := j.target_mem
  let a : U := ⟨f y, fy⟩
  let c : U := ⟨f z, fz⟩
  have eq : leg f y z = leg (incl U) a c := by
    let p := j.somePath
    let r : Path a c :=
      ⟨⟨fun t => ⟨f (p t), j.somePath_mem t⟩,
        (f.continuous.comp p.continuous).subtype_mk _⟩,
        Subtype.ext (congrArg f p.source), Subtype.ext (congrArg f p.target)⟩
    rw [leg_eq f p, leg_eq (incl U) r]
    rfl
  refine ⟨⟨lift f b q z, fz⟩, ?_, rfl⟩
  change (q.trans (leg f b y)).trans (leg (incl U) a u) ∈ A at hy
  change (q.trans (leg f b z)).trans (leg (incl U) c u) ∈ A
  erw [← leg_trans f b y z, eq, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, leg_trans, ← Path.Homotopic.Quotient.trans_assoc]
  exact hy

theorem evenlyCovered (x : X) [LocallyPathConnectedSpace X] {U : Set X}
    [SimplyConnectedSpace U] (op : IsOpen U) (u : U) :
    IsEvenlyCovered (Space.pt (x := x)) u.val (Space.pt (x := x) ⁻¹' {u.val}) := by
  let : TopologicalSpace (Path.Homotopic.Quotient x u.val) := ⊥
  let : DiscreteTopology (Path.Homotopic.Quotient x u.val) := ⟨rfl⟩
  let : LocallyPathConnectedSpace U := op.locallyPathConnectedSpace
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage
    («I» := Path.Homotopic.Quotient x u.val)
  refine ⟨inferInstance, U, u.property, op, op.preimage (continuous x), ?_, ?_⟩
  · exact {
      toFun := fun z => (⟨z.val.pt,z.property⟩,sheet u z)
      invFun := fun y => ⟨lift (incl U) u y.2 y.1, y.1.property⟩
      left_inv := by
        rintro ⟨⟨y,r⟩,h⟩
        apply Subtype.ext
        let v : U := ⟨y,h⟩
        change Space.mk y ((r.trans (leg (incl U) v u)).trans (leg (incl U) u v)) = ⟨y,r⟩
        erw [Path.Homotopic.Quotient.trans_assoc, leg_trans, leg_self,
          Path.Homotopic.Quotient.trans_refl]
      right_inv := by
        rintro ⟨v,r⟩
        refine Prod.ext rfl ?_
        change (r.trans (leg (incl U) u v)).trans (leg (incl U) v u) = r
        erw [Path.Homotopic.Quotient.trans_assoc, leg_trans, leg_self,
          Path.Homotopic.Quotient.trans_refl]
      continuous_toFun := (((continuous x).comp continuous_subtypeVal).subtype_mk _).prodMk
        (sheet_cont op u)
      continuous_invFun := continuous_prod_of_discrete_right.mpr
        (fun q => (cont_lift (incl U) u q).subtype_mk _) }
  · exact fun _ => rfl

theorem contractible_open [ChartedSpace Plane X] (y : X) :
    ∃ U : Set X, y ∈ U ∧ IsOpen U ∧ ContractibleSpace U := by
  let e := chartAt Plane y
  have hy : y ∈ e.source := mem_chart_source Plane y
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hy)
  have hb := Metric.mem_ball_self (x := e y) hr
  have : ContractibleSpace (Metric.ball (e y) r) :=
    (convex_ball (e y) r).contractibleSpace ⟨_,hb⟩
  exact ⟨e.symm '' Metric.ball (e y) r, ⟨e y,hb,e.left_inv hy⟩,
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball sub,
    (e.symm.homeomorphOfImageSubsetSource sub rfl).symm.contractibleSpace⟩

theorem covering [ChartedSpace Plane X] (x : X) : IsCoveringMap (Space.pt (x := x)) := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  intro y
  obtain ⟨U,h,o,c⟩ := contractible_open y
  exact evenlyCovered x o ⟨y,h⟩

private theorem cast_end {a b a' b' : X} (ha : a' = a) (hb : b' = b)
    (q : Path.Homotopic.Quotient x a) (r : Path.Homotopic.Quotient a' b') :
    Space.mk b' ((q.cast rfl ha).trans r) =
      Space.mk b (q.trans (r.cast ha.symm hb.symm)) := by
  subst a' b'
  simp

private theorem lift_path {a b : X} (γ : Path a b) (q : Path.Homotopic.Quotient x a) :
    ∃ Γ : C(I,Space x), Space.pt ∘ Γ = γ ∧ Γ 0 = ⟨a,q⟩ ∧
      Γ 1 = ⟨b,q.trans (.mk γ)⟩ := by
  have : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  let f := γ.toContinuousMap
  let r : Path.Homotopic.Quotient x (f 0) := q.cast rfl γ.source
  refine ⟨⟨lift f 0 r, cont_lift f 0 r⟩, rfl, ?_, ?_⟩
  · change Space.mk (f 0) ((q.cast rfl γ.source).trans (leg f 0 0)) = ⟨a,q⟩
    erw [cast_end γ.source γ.source, leg_self]
    have aux {u v : X} (h : v = u) :
        (Path.Homotopic.Quotient.refl u).cast h h = .refl v := by subst v; simp
    erw [aux, Path.Homotopic.Quotient.trans_refl]
  · change Space.mk (f 1) ((q.cast rfl γ.source).trans (leg f 0 1)) = ⟨b,q.trans (.mk γ)⟩
    let p : Path (0:I) 1 := ⟨ContinuousMap.id I,rfl,rfl⟩
    erw [cast_end γ.source γ.target,leg_eq f p]
    rfl

theorem path_connected (x : X) : PathConnectedSpace (Space x) := by
  let o := Space.mk x (.refl x)
  have joins : ∀ y : Space x, Joined o y := by
    rintro ⟨y,q⟩
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨g,_,hg,hg'⟩ := lift_path p (.refl x)
    rw [Path.Homotopic.Quotient.refl_trans] at hg'
    exact ⟨⟨g,hg,hg'⟩⟩
  exact ⟨⟨o⟩, fun a b => (joins a).symm.trans (joins b)⟩

private theorem endpoint [ChartedSpace Plane X] (u v : Space x)
    (p : Path.Homotopic.Quotient u v) :
    u.path.trans (p.map ⟨Space.pt,continuous x⟩) = v.path := by
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨g,hg,h₀,h₁⟩ := lift_path (γ.map (continuous x)) u.path
  have eg : g = γ.toContinuousMap := ContinuousMap.coe_injective
    ((covering x).eq_of_comp_eq g.continuous γ.continuous hg 0 (h₀.trans γ.source.symm))
  have e := (h₁.symm.trans (DFunLike.congr_fun eg 1)).trans γ.target
  exact (Space.mk.inj e).2.eq

theorem simply_connected [ChartedSpace Plane X] (x : X) :
    SimplyConnectedSpace (Space x) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨path_connected x, ?_⟩
  intro u v
  constructor
  intro p q
  apply (covering x).injective_path_homotopic_map u v
  have e := congrArg (fun r => u.path.symm.trans r)
    ((endpoint u v p).trans (endpoint u v q).symm)
  simpa only [← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] using e

theorem hausdorff [ChartedSpace Plane X] [T2Space X] (x : X) : T2Space (Space x) := by
  constructor
  intro a b ne
  by_cases h : a.pt = b.pt
  · exact (covering x).isSeparatedMap a b h ne
  obtain ⟨U,V,oU,oV,ha,hb,d⟩ := t2_separation h
  exact ⟨_,_,oU.preimage (continuous x), oV.preimage (continuous x),ha,hb,d.preimage _⟩

@[instance_reducible]
def atlas [ChartedSpace Plane X] (x : X) : ChartedSpace Plane (Space x) where
  atlas := univ
  chartAt z := ((covering x).isLocalHomeomorph.localInverseAt z).symm.trans
    (chartAt Plane z.pt)
  mem_chart_source z := by
    refine ⟨(covering x).isLocalHomeomorph.self_mem_localInverseAt_target,?_⟩
    change ((covering x).isLocalHomeomorph.localInverseAt z).symm z ∈ (chartAt Plane z.pt).source
    rw [IsLocalHomeomorph.localInverseAt_symm]
    exact mem_chart_source Plane _
  chart_mem_atlas _ := trivial

end Universal

theorem exists_universal (X : Type) [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace Plane X] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SimplyConnectedSpace E)
      (_ : ChartedSpace Plane E) (p : E → X), IsCoveringMap p ∧ Surjective p := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let x := Classical.arbitrary X
  refine ⟨Universal.Space x, inferInstance, Universal.hausdorff x, Universal.simply_connected x,
    Universal.atlas x, Universal.Space.pt, Universal.covering x, ?_⟩
  intro y
  exact ⟨⟨y,.mk (PathConnectedSpace.somePath x y)⟩,rfl⟩

end Surface.Epstein
end
#print axioms Surface.Epstein.exists_universal
