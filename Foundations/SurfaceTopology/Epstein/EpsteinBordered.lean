/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinHalfPush
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoJoin
public import Foundations.SurfaceTopology.Epstein.EpsteinTheorem

/-! Surfaces with boundary: the boundary charts are actual half-plane charts,
not assumed collars. The interior carries its usual planar atlas. -/
@[expose] public section
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] {B : Set S}

structure BoundaryCharts (B : Set S) : Prop where
  closed : IsClosed B
  chart (x : B) : ∃ c : OpenPartialHomeomorph S HalfPlane,
    x.val ∈ c.source ∧ c x.val = 0 ∧
    ∀ y ∈ c.source, y ∈ B ↔ (c y).val.1 = 0

theorem BoundaryCharts.patch (h : BoundaryCharts B) (x : B)
    {V : Set S} (op : IsOpen V) (mem : x.val ∈ V) :
    ∃ p : Patch B Bᶜ, 0 < p.w x ∧
      (∀ y ∉ V, p.j y = y) ∧ (∀ z : B, z.val ∉ V → p.w z = 0) := by
  obtain ⟨c,src,zero,core⟩ := h.chart x
  apply half_push_supported c x src zero _ V op mem
  filter_upwards [c.open_target.mem_nhds (zero ▸ c.map_source src)] with z hz
  have e := core (c.symm z) (c.map_target hz)
  rw [c.right_inv hz] at e
  exact ⟨e, ⟨fun n => lt_of_le_of_ne z.property (fun eq => n (e.mpr eq.symm)),
    fun l n => l.ne' (e.mp n)⟩⟩

def Patch.idPatch (B A : Set S) : Patch B A where
  toStrip := Strip.empty B A
  j := id
  cj := continuous_id
  ij := injective_id
  inside _ h := h
  tip _ := rfl
  avoid _ _ h k := (k.not_ge h).elim

/-- On any compact subset of the surface a finite composition of local
inward pushes moves every point into the interior. The prescribed closed
set in the interior is fixed pointwise. No global collar is needed. -/
theorem BoundaryCharts.push_compact (h : BoundaryCharts B)
    {L F : Set S} (k : IsCompact L) (cl : IsClosed F) (dis : Disjoint F B) :
    ∃ j : S → S, Continuous j ∧ (∀ y ∈ F, j y = y) ∧ MapsTo j L Bᶜ ∧ MapsTo j Bᶜ Bᶜ := by
  classical
  let K : Set B := Subtype.val ⁻¹' L
  have kc : IsCompact K :=
    (h.closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage k)
  have patch (x : B) : ∃ p : Patch B Bᶜ, 0 < p.w x ∧ ∀ y ∈ F, p.j y = y := by
    obtain ⟨p,pos,fix,_⟩ := h.patch x cl.isOpen_compl
      (show x.val ∉ F from fun m => disjoint_left.mp dis m x.property)
    exact ⟨p,pos,fun y m => fix y (show y ∉ Fᶜ from fun n => n m)⟩
  choose p pos fix using patch
  let O (x : B) : Set B := {z | 0 < (p x).w z}
  obtain ⟨s,hs⟩ := kc.elim_finite_subcover O (fun x => isOpen_lt continuous_const (p x).cw)
    (fun y _ => mem_iUnion.mpr ⟨y,pos y⟩)
  have step (s : Finset B) : ∃ j : S → S, Continuous j ∧ (∀ y ∈ F, j y = y) ∧
      MapsTo j Bᶜ Bᶜ ∧ ∀ x : B, j x.val ∈ Bᶜ ∨
        (j x.val = x.val ∧ x ∉ ⋃ i ∈ s, O i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,continuous_id,fun _ _ => rfl,fun _ m => m,fun _ => Or.inr ⟨rfl,by simp⟩⟩
    | @insert a s _ ih =>
      obtain ⟨j,cj,fj,ij,bj⟩ := ih
      refine ⟨(p a).j ∘ j,(p a).cj.comp cj,fun y m => by simp only [comp_apply,fj y m,fix a y m],
        fun y m => (p a).inside _ (ij m),?_⟩
      intro x
      rcases bj x with b|⟨e,n⟩
      · exact Or.inl ((p a).inside _ b)
      change (p a).j (j x.val) ∈ Bᶜ ∨ ((p a).j (j x.val) = x.val ∧ _)
      rw [e,(p a).tip]
      by_cases w : 0 < (p a).w x
      · exact Or.inl ((p a).into x _ w le_rfl)
      have z : (p a).w x = 0 := le_antisymm (le_of_not_gt w) ((p a).nn x)
      rw [z,(p a).zero]
      exact Or.inr ⟨rfl,fun m => by
        obtain ⟨i,hi,mi⟩ := mem_iUnion₂.mp m
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact w mi
        exact n (mem_iUnion₂.mpr ⟨i,hi,mi⟩)⟩
  obtain ⟨j,cj,fj,ij,bj⟩ := step s
  refine ⟨j,cj,fj,?_,ij⟩
  intro y m
  by_cases b : y ∈ B
  · let x : B := ⟨y,b⟩
    exact (bj x).resolve_right (fun z => z.2 (hs (show x ∈ K from m)))
  exact ij b

/-- Free homotopies between interior curves can be taken entirely in the
interior, without any assumption of compactness on the ambient surface. -/
theorem BoundaryCharts.interior_homotopic (h : BoundaryCharts B)
    {f g : C(Circle,S)} (hf : ∀ z, f z ∈ Bᶜ) (hg : ∀ z, g z ∈ Bᶜ)
    (hom : f.Homotopic g) :
    (⟨fun z => ⟨f z,hf z⟩,f.continuous.subtype_mk _⟩ : C(Circle,↥(Bᶜ))).Homotopic
    (⟨fun z => ⟨g z,hg z⟩,g.continuous.subtype_mk _⟩ : C(Circle,↥(Bᶜ))) := by
  obtain ⟨H⟩ := hom
  have k : IsCompact (range H) := isCompact_range H.continuous
  have cl : IsClosed (range f ∪ range g) :=
    (isCompact_range f.continuous).isClosed.union (isCompact_range g.continuous).isClosed
  have d : Disjoint (range f ∪ range g) B := by
    apply disjoint_left.mpr
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
    exact hf z
    exact hg z
  obtain ⟨j,cj,fix,inside,_⟩ := h.push_compact k cl d
  refine ⟨⟨⟨fun z => ⟨j (H z),inside (mem_range_self _)⟩,
    (cj.comp H.continuous).subtype_mk _⟩,?_ ,?_⟩⟩
  · intro z
    apply Subtype.ext
    change j (H (0,z)) = f z
    rw [H.apply_zero,fix _ (Or.inl (mem_range_self _))]
  · intro z
    apply Subtype.ext
    change j (H (1,z)) = g z
    rw [H.apply_one,fix _ (Or.inr (mem_range_self _))]

/-- Baer–Epstein for interior curves in an arbitrary second-countable
orientable surface with boundary. The ambient isotopy fixes a neighborhood
of the entire boundary (the support is compact in the interior). -/
theorem baer_epstein_with_boundary [SecondCountableTopology S]
    [ChartedSpace Plane ↥(Bᶜ)] [OrientedSurface ↥(Bᶜ)]
    (hB : BoundaryCharts B) {f g : C(Circle,S)}
    (hf : IsEmbedding f) (hg : IsEmbedding g)
    (fi : ∀ z, f z ∈ Bᶜ) (gi : ∀ z, g z ∈ Bᶜ)
    (hom : f.Homotopic g) (nd : ¬ BoundsDisk (range f)) :
    ∃ K : Set S, IsCompact K ∧ Disjoint K B ∧ ∃ a : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap Kᶜ ∧
      ∀ z, a (f z) = g z := by
  let u : C(Circle,↥(Bᶜ)) := ⟨fun z => ⟨f z,fi z⟩,f.continuous.subtype_mk _⟩
  let v : C(Circle,↥(Bᶜ)) := ⟨fun z => ⟨g z,gi z⟩,g.continuous.subtype_mk _⟩
  have hu : IsEmbedding u := IsEmbedding.of_comp (f := u) (g := Subtype.val)
    u.continuous continuous_subtypeVal hf
  have hv : IsEmbedding v := IsEmbedding.of_comp (f := v) (g := Subtype.val)
    v.continuous continuous_subtypeVal hg
  have n : ¬ BoundsDisk (range u) := by
    intro d
    apply nd
    have r := d.rel (P := ∅) (by simp : Bᶜ ⊆ (∅ : Set S)ᶜ)
    obtain ⟨k,i,e,_⟩ := r
    exact ⟨k,i,e.trans (by rw [← range_comp]; rfl)⟩
  obtain ⟨K,k,sub,a,iso,m⟩ := theorem_2_1_open hB.closed.isOpen_compl hu hv
    (hB.interior_homotopic fi gi hom) n
  exact ⟨K,k,disjoint_left.mpr (fun _ hk => sub hk),a,iso,m⟩

end Surface.Epstein
end
