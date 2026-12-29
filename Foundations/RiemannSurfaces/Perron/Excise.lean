/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.BorderedDisk
@[expose] public section


open Topology TopologicalSpace Filter Set Metric Complex
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {Z Y : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [TopologicalSpace Y]
  {i : Z → Y}

structure Patch (i : Z → Y) where
  h : Border i
  e : OpenPartialHomeomorph Z ℂ
  he : e ∈ atlas ℂ Z
  inc : closedBall 0 2 ⊆ e.target

namespace Patch
variable (P : Patch i)

def D := P.e.symm '' ball 0 1
def K := P.e.symm '' closedBall 0 1
def S := P.e.symm '' sphere 0 1
def T := (i '' P.D)ᶜ
def B : Set P.T := Subtype.val ⁻¹' (range i)ᶜ
def A : Set P.T := Subtype.val ⁻¹' (i '' P.S)

lemma small : closedBall 0 1 ⊆ P.e.target :=
  (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2)).trans P.inc

lemma op : IsOpen P.D :=
  P.e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans P.small)

lemma kc : IsCompact P.K :=
  (isCompact_closedBall _ _).image_of_continuousOn (P.e.continuousOn_symm.mono P.small)

lemma sc : IsCompact P.S :=
  (isCompact_sphere _ _).image_of_continuousOn
    (P.e.continuousOn_symm.mono (sphere_subset_closedBall.trans P.small))

lemma compact [CompactSpace Y] : CompactSpace P.T :=
  isCompact_iff_compactSpace.mp (P.h.emb.isOpenMap _ P.op).isClosed_compl.isCompact

lemma part : P.K = P.D ∪ P.S := by
  unfold D K S
  rw [← image_union]
  rw [ball_union_sphere]

lemma outside {z : ℂ} (hz : z ∈ closedBall 0 2) (n : z ∉ closedBall (0:ℂ) 1) :
    P.e.symm z ∉ P.K := by
  rintro ⟨w,m,a⟩
  exact n ((P.e.symm.injOn (P.small m) (P.inc hz) a) ▸ m)

lemma keeps {z : ℂ} (m : z ∈ ringK) : i (P.e.symm z) ∈ P.T := by
  rintro ⟨_,⟨w,b,rfl⟩,a⟩
  exact m.2 ((P.e.symm.injOn (P.small (ball_subset_closedBall b))
    (P.inc m.1) (P.h.emb.injective a)) ▸ b)

def γ (z : ℂ) : P.T :=
  if h : z ∈ ringK then ⟨_,P.keeps h⟩
  else ⟨_,P.keeps (ringOne (show (1:ℂ) ∈ sphere 0 1 by simp))⟩

lemma gamma {z : ℂ} (m : z ∈ ringK) : (P.γ z).val = i (P.e.symm z) := by
  simp only [γ,dite_eq_left m]

def backY (y : Y) := Function.extend i id (fun _ => P.e.symm 0) y

lemma back_i (x : Z) : P.backY (i x) = x := P.h.emb.injective.extend_apply _ _ _

def ret (t : P.T) := P.backY t.val

lemma ret_cont : ContinuousOn P.ret P.Bᶜ := by
  rw [P.h.emb.isEmbedding.continuousOn_iff]
  apply continuous_subtypeVal.continuousOn.congr
  intro t ht
  obtain ⟨x,hx⟩ := not_not.mp (show ¬ t.val ∉ range i from ht)
  simp only [Function.comp_apply,ret,← hx,P.back_i]

variable [T2Space Z]

def X : Opens Z := ⟨P.Kᶜ,P.kc.isClosed.isOpen_compl⟩

def j (x : P.X) : P.T :=
  ⟨i x.val,by
    rintro ⟨w,h,a⟩
    exact x.property (show x.val ∈ P.K from P.h.emb.injective a ▸
      (show w ∈ P.K from P.part.symm ▸ Or.inl h))⟩

lemma neX : Nonempty P.X :=
  ⟨⟨P.e.symm 2,P.outside (by simp) (by simp)⟩⟩

lemma ret_j (x : P.X) : P.ret (P.j x) = x.val := P.back_i _

lemma j_range (t : P.T) : t ∈ range P.j ↔ ∃ x : Z, x ∉ P.K ∧ i x = t.val := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,x.property,rfl⟩
  rintro ⟨x,n,e⟩
  exact ⟨⟨x,n⟩,Subtype.ext e⟩

lemma boundary : (range P.j)ᶜ = P.B ∪ P.A := by
  ext t
  constructor
  · intro n
    by_cases h : t.val ∈ range i
    · obtain ⟨x,e⟩ := h
      have a : x ∈ P.K := by by_contra b; exact n ((P.j_range t).mpr ⟨x,b,e⟩)
      rw [P.part] at a
      exact Or.inr ⟨x,a.resolve_left (fun b => t.property ⟨x,b,e⟩),e⟩
    exact Or.inl h
  rintro (h|⟨x,a,e⟩) m
  · obtain ⟨x,_,e⟩ := (P.j_range t).mp m
    exact h ⟨x,e⟩
  obtain ⟨y,n,l⟩ := (P.j_range t).mp m
  apply n
  rw [P.part,← P.h.emb.injective (e.trans l.symm)]
  exact Or.inr a

omit [T2Space Z] in
lemma neB : P.B.Nonempty := by
  obtain ⟨y,n⟩ := P.h.edge
  exact ⟨⟨y,fun m => n (image_subset_range _ _ m)⟩,n⟩

omit [T2Space Z] in
lemma dis : Disjoint P.B P.A := by
  rw [Set.disjoint_left]
  intro t a b
  exact a (image_subset_range _ _ b)

omit [T2Space Z] in
lemma ac [T2Space Y] : IsClosed P.A :=
  (P.sc.image P.h.emb.continuous).isClosed.preimage continuous_subtypeVal

omit [T2Space Z] in
lemma bc : IsClosed P.B := P.h.emb.isOpen_range.isClosed_compl.preimage continuous_subtypeVal

lemma embedding [T2Space Y] : IsOpenEmbedding P.j := by
  have c : Continuous P.j := (P.h.emb.continuous.comp continuous_subtypeVal).subtype_mk _
  have t : IsEmbedding (Subtype.val ∘ P.j) :=
    P.h.emb.isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨IsEmbedding.of_comp c continuous_subtypeVal t,?_⟩
  rw [← isClosed_compl_iff,P.boundary]
  exact P.bc.union P.ac

omit [T2Space Z] in
lemma preA {t : P.T} (ht : t ∈ P.A) :
    P.ret t ∈ P.e.source ∧ P.e (P.ret t) ∈ sphere 0 1 := by
  obtain ⟨_,⟨z,hz,rfl⟩,a⟩ := ht
  have k := P.small (sphere_subset_closedBall hz)
  unfold ret
  rw [← a,P.back_i,P.e.right_inv k]
  exact ⟨P.e.map_target k,hz⟩

lemma chartContains (z) (hz : z ∈ ringD) :
    z ∈ (P.e.subtypeRestr P.neX).target := by
  have b := (ringSub hz).1
  let x : P.X := ⟨P.e.symm z,P.outside b hz.2⟩
  have a := P.e.map_subtype_source P.neX (x := x) (P.e.map_target (P.inc b))
  simpa only [x,P.e.right_inv (P.inc b)] using a

variable [T2Space Y] [IsManifold 𝓘(ℂ) ω Z]

def cut : Cut P.j P.B where
  A := P.A
  boundary := P.boundary
  cb := P.bc
  ca := P.ac
  dis := P.dis
  ne := P.neB
  φ := P.e ∘ P.ret
  cφ := P.e.continuousOn.comp (P.ret_cont.mono (fun _ h => fun n => P.dis.le_bot ⟨n,h⟩))
    (fun _ ht => (P.preA ht).1)
  one := fun _ h => (P.preA h).2
  γ := P.γ
  cg := IsEmbedding.subtypeVal.continuousOn_iff.mpr
    ((P.h.emb.continuous.comp_continuousOn (P.e.continuousOn_symm.mono
      (sdiff_subset.trans P.inc))).congr (fun _ hz => P.gamma hz))
  atOne := fun z hz => ⟨_,⟨z,hz,rfl⟩,(P.gamma (ringOne hz)).symm⟩
  inverse := by
    intro z hz
    have t := ringOne hz
    simp only [Function.comp_apply,ret,P.gamma t,P.back_i,P.e.right_inv (P.inc t.1)]
  atTwo := by
    intro z hz
    have t := ringTwo hz
    apply (P.j_range _).mpr
    exact ⟨_,P.outside t.1 (by simp only [mem_sphere,dist_zero_right] at hz; simp [hz]),
      (P.gamma t).symm⟩
  j := P.e.subtypeRestr P.neX
  hj := StructureGroupoid.subtypeRestr_mem_maximalAtlas P.he P.neX
  incl := fun _ hz => P.chartContains _ hz
  chart := by
    intro z hz
    apply Subtype.ext
    exact (P.gamma (ringSub hz)).trans (congrArg i (P.e.subtypeRestr_symm_eqOn P.neX (P.chartContains z hz)))

def E := (P.X.openPartialHomeomorphSubtypeCoe P.neX).symm

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Z] in
lemma es : P.E.source = P.Kᶜ := P.X.openPartialHomeomorphSubtypeCoe_target P.neX

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Z] in
lemma ev (z) (hz : z ∈ P.E.source) : (P.E z).val = z := P.E.left_inv hz

def filling : Filling P.cut Z where
  e := P.e
  he := P.he
  inc := P.inc
  E := P.E
  src := P.es
  overlap := by
    intro z hz
    apply Subtype.ext
    have m : P.e.symm z ∈ P.E.source := by
      rw [P.es]
      exact P.outside (ringSub hz).1 hz.2
    exact (P.ev _ m).trans (P.e.subtypeRestr_symm_eqOn P.neX (P.chartContains z hz))
  analytic := by
    intro k hk l hl z hz a b
    obtain ⟨x,rfl⟩ := Opens.chart_eq P.neX hl
    rw [OpenPartialHomeomorph.subtypeRestr_source] at b
    change (P.E (k.symm z)).val ∈ (chartAt ℂ x.val).source at b
    rw [P.ev _ a] at b
    apply (change_analytic (chart_mem_atlas ℂ x.val) hk hz b).congr
    filter_upwards [(k.symm.continuousAt hz) (P.E.open_source.mem_nhds a)] with w hw
    exact congrArg (chartAt ℂ x.val) (P.ev _ hw).symm
