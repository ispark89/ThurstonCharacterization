/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnulusNeighborhood
public import Foundations.SurfaceTopology.Epstein.EpsteinUncap
@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
namespace Cut
variable (D : Cut S)

/-- Identifying the boundary circles creates no new connections between
the sides of the original curve. -/
theorem joined_iff : Joined (D.cap false) (D.cap true) ↔
    Joined (D.incl (D.edge false 1)) (D.incl (D.edge true 1)) := by
  constructor
  · intro h
    have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
    have : LocallyPathConnectedSpace ↥((D.level mid)ᶜ) :=
      (D.closed_level mid).isOpen_compl.locallyPathConnectedSpace
    let U := pathComponent (D.incl (D.edge false 1))
    have cl : IsClopen U := by
      unfold U; rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent
    have ci : Continuous D.incl := continuous_subtypeVal.subtype_mk _
    let V := D.incl ⁻¹' U
    have sat : D.caps.q ⁻¹' (D.caps.q '' V) = V := by
      apply Subset.antisymm _ (subset_preimage_image _ _)
      rintro x ⟨y,hy,e⟩
      have edge (i : Bool) (a b : Circle) : Joined (D.incl (D.edge i a)) (D.incl (D.edge i b)) :=
        (show Joined a b from ⟨PathConnectedSpace.somePath _ _⟩).map (ci.comp (D.edge_cont i))
      rcases (D.caps.eq _ _).mp e with rfl|⟨⟨a,rfl⟩,⟨b,rfl⟩⟩|⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      · exact hy
      · exact Joined.trans hy (edge false a b)
      · exact Joined.trans hy (edge true a b)
    have cv : IsClopen (D.caps.q '' V) := by
      apply (isQuotientMap_quotient_mk' (s:=D.caps.rel)).isClopen_preimage.mp
      change IsClopen (D.caps.q ⁻¹' (D.caps.q '' V))
      rw [sat]; exact cl.preimage ci
    have first : D.cap false ∈ D.caps.q '' V :=
      ⟨D.edge false 1,mem_pathComponent_self _,rfl⟩
    have last := (isPreconnected_range h.somePath.continuous).subset_isClopen cv
      ⟨_,⟨0,h.somePath.source⟩,first⟩ (show D.cap true ∈ range h.somePath from ⟨1,h.somePath.target⟩)
    exact (show D.edge true 1 ∈ V by rw [← sat]; exact last)
  · intro h
    obtain ⟨R,r⟩ := D.off_core
    have m := h.map R.continuous
    rw [r,r] at m; exact m

/-- Epstein's dichotomy at the disk stage. In the second alternative
the disk contains both poles, hence the original sides are joined. -/
theorem alternatives {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    (model : PlaneOrSphere (pathComponent (D.beta out 0))) :
    (∃ i, ∀ O : Set S, IsOpen O → (∀ z, (D.edge i z).val ∈ O) →
      ∃ (A : Set S) (e : Circle × I ≃ₜ A), annulusLevel e 0 = range g ∧
        annulusLevel e 1 ⊆ O ∧ Disjoint A (range D.b)) ∨
    (Joined (D.incl (D.edge false 1)) (D.incl (D.edge true 1)) ∧
      ∃ k : C(UnitDisk,D.caps.Space), Injective k ∧
        k '' {z | ‖z.val‖ = 1} = range (D.beta out) ∧
        ∀ i, ∃ z, k z = D.cap i ∧ ‖z.val‖ < 1) := by
  obtain ⟨k,inj,bd,⟨i,hi⟩,inside,sep⟩ := D.disk_and_poles hf hg free level out essential model
  by_cases one : ∀ j, D.cap j ∈ range k → j = i
  · exact Or.inl ⟨i,fun _ op near => D.annulus_near_edge out inj bd hi one op near⟩
  push Not at one
  obtain ⟨j,hj,ne⟩ := one
  right
  refine ⟨D.joined_iff.mp ?_,k,inj,bd,?_⟩
  · by_contra n; exact ne ((sep n).unique hj hi)
  · intro b
    have mem : D.cap b ∈ range k := by
      rcases (show b = i ∨ b = j by cases b <;> cases i <;> cases j <;> simp_all only [ne_eq,
        not_true_eq_false, Bool.false_eq_true,Bool.true_eq_false,or_true,true_or]) with e|e
      · rwa [e]
      · rwa [e]
    obtain ⟨z,hz⟩ := mem
    exact ⟨z,hz,inside b z hz⟩

/-- This is the remaining exceptional configuration of Lemma 2.4,
expressed before identifying the topology of the subsurface. -/
def DoubleCap {g : ℝ → S} (out : Disjoint (range D.b) (range g)) : Prop :=
  Joined (D.incl (D.edge false 1)) (D.incl (D.edge true 1)) ∧
  ∃ k : C(UnitDisk,D.caps.Space), Injective k ∧
    k '' {z | ‖z.val‖ = 1} = range (D.beta out) ∧
    ∀ i, ∃ z, k z = D.cap i ∧ ‖z.val‖ < 1
end Cut

/-- Shrink the chosen bicollar inside an arbitrary neighborhood of the
first curve. The model hypothesis is needed only for the actual cut. -/
theorem disjoint_reduction {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (free : Free ∅ f g) (dis : Disjoint (range f) (range g))
    (bc : Bicollar (range f)) (essential : ¬ BoundsDisk (range g))
    {O : Set S} (op : IsOpen O) (near : range f ⊆ O) :
    ∃ (D : Cut S) (out : Disjoint (range D.b) (range g)),
      D.level mid = range f ∧ range D.b ⊆ O ∧
      (Cut.PlaneOrSphere (pathComponent (D.beta out 0)) →
        (∃ (A : Set S) (e : Circle × I ≃ₜ A), annulusLevel e 0 = range g ∧
          annulusLevel e 1 ⊆ O ∧ Disjoint A (range f)) ∨ D.DoubleCap out) := by
  have cl : IsClosed (range g) :=
    (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  obtain ⟨D,lev,avoid⟩ := Cut.exists_avoiding bc (cl.union op.isClosed_compl)
    (disjoint_union_right.mpr ⟨dis,disjoint_left.mpr (fun _ h k => k (near h))⟩)
  obtain ⟨out,ext⟩ := disjoint_union_right.mp avoid
  have sub : range D.b ⊆ O := fun x h => by by_contra k; exact disjoint_left.mp ext h k
  refine ⟨D,out,lev,sub,fun model => ?_⟩
  rcases D.alternatives hf hg free lev out essential model with ⟨i,k⟩|h
  · obtain ⟨A,e,l,r,off⟩ := k O op (fun z => sub ⟨(z,if i then 1 else 0),rfl⟩)
    exact Or.inl ⟨A,e,l,r,off.mono_right (by rw [← lev]; rintro _ ⟨z,rfl⟩; exact mem_range_self _)⟩
  · exact Or.inr h

/-- A compact-surface consequence using the existing annulus isotopy.
The target is a circle in the prescribed neighborhood, not yet the core. -/
theorem isotopy_into_neighborhood [CompactSpace S] {f g : ℝ → S}
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (dis : Disjoint (range f) (range g)) (bc : Bicollar (range f))
    (essential : ¬ BoundsDisk (range g)) {O : Set S} (op : IsOpen O) (near : range f ⊆ O)
    (model : ∀ (D : Cut S) (out : Disjoint (range D.b) (range g)),
      D.level mid = range f → range D.b ⊆ O → Cut.PlaneOrSphere (pathComponent (D.beta out 0)))
    (sep : ∀ D : Cut S, D.level mid = range f → range D.b ⊆ O →
      ¬ Joined (D.incl (D.edge false 1)) (D.incl (D.edge true 1))) :
    ∃ B : Set S, B ⊆ O ∧ Disjoint B (range f) ∧ CurveIsotopic ∅ (range g) B := by
  obtain ⟨D,out,lev,sub,k⟩ := disjoint_reduction hf hg free dis bc essential op near
  rcases k (model D out lev sub) with ⟨A,e,l,r,off⟩|h
  · have iso := surface_annulus_boundary_isotopic e isClosed_empty (disjoint_empty _)
    rw [l] at iso
    exact ⟨_,r,off.mono_left (by rintro _ ⟨z,rfl⟩; exact (e (z,1)).property),iso⟩
  · exact (sep D lev sub h.1).elim
end Surface.Epstein
end
open Surface.Epstein
#print axioms Cut.joined_iff
#print axioms Cut.alternatives
#print axioms disjoint_reduction
#print axioms isotopy_into_neighborhood
