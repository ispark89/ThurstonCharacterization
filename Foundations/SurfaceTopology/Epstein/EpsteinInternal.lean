/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoChart
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoPush
public import Foundations.SurfaceTopology.Epstein.EpsteinSelect
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance

/-! # A nonseparating circle in the interior of the compact side
A finite family of local ambient pushes sends the entire rim to the interior.
The classification of closed surfaces is not needed. -/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Disk
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W K : Set S}

variable [T2Space S] [ChartedSpace Plane S] [ConnectedSpace S]

/-- A push in a chart is an ambient homeomorphism. A frontier point
is either moved into the region or fixed. -/
private theorem move_rim (r : Region U) (x : frontier U) :
    ∃ e : S ≃ₜ S, e x.val ∈ U ∧ MapsTo e U U ∧
      ∀ y ∈ frontier U, e y ∈ U ∨ e y = y := by
  obtain ⟨c,src,zero,core⟩ := side_chart r.rim isOpen_univ (subset_univ _) r.op
    r.split.ob r.split.dis (r.split.cover.trans (Set.ext fun _ => ⟨fun m => ⟨trivial,m⟩,fun m => m.2⟩))
      Subset.rfl r.split.fb.symm.subset x
  obtain ⟨p,px,cl⟩ := chart_push_closed c x src zero core
  have op : IsOpenMap p.j := fun _ v => surface_invariance_of_domain v p.cj.continuousOn p.ij.injOn
  have all : range p.j = univ :=
    IsClopen.eq_univ ⟨cl,op.isOpen_range⟩ ⟨p.j x.val,mem_range_self _⟩
  refine ⟨(Equiv.ofBijective p.j ⟨p.ij,range_eq_univ.mp all⟩).toHomeomorphOfContinuousOpen p.cj op,
    ?_,fun _ h => p.inside _ h,?_⟩
  · change p.j x.val ∈ U
    rw [p.tip]
    exact p.into x _ px le_rfl
  · intro y hy
    let z : frontier U := ⟨y,hy⟩
    change p.j z.val ∈ U ∨ p.j z.val = z.val
    rw [p.tip]
    rcases eq_or_lt_of_le (p.nn z) with t|t
    · exact Or.inr (by rw [← t,p.zero])
    exact Or.inl (p.into z _ t le_rfl)

/-- Push the closed side into its own interior. -/
theorem Region.push_closure (r : Region U) : ∃ e : S ≃ₜ S, e '' closure U ⊆ U := by
  classical
  choose e m keep move using move_rim r
  let O (x : frontier U) := e x ⁻¹' U
  obtain ⟨s,cov⟩ := r.rim.compact.elim_finite_subcover O
    (fun x => r.op.preimage (e x).continuous)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,m ⟨y,hy⟩⟩)
  suffices stmt : ∀ t : Finset (frontier U), ∃ g : S ≃ₜ S, MapsTo g U U ∧
      MapsTo g (frontier U ∩ ⋃ x ∈ t, O x) U by
    obtain ⟨g,k,l⟩ := stmt s
    refine ⟨g,image_subset_iff.mpr ?_⟩
    rw [closure_eq_self_union_frontier]
    exact union_subset k (fun _ a => l ⟨a,cov a⟩)
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _,fun _ h => h,by simp [MapsTo]⟩
  | @insert a t _ ih =>
    obtain ⟨g,k,l⟩ := ih
    refine ⟨(e a).trans g,k.comp (keep a),?_⟩
    rintro y ⟨hy,h⟩
    change g (e a y) ∈ U
    obtain ⟨i,hi,iy⟩ := mem_iUnion₂.mp h
    rcases Finset.mem_insert.mp hi with e'|q
    · subst i; exact k iy
    rcases move a y hy with u|v
    · exact k u
    rw [v]
    exact l ⟨hy,mem_iUnion₂.mpr ⟨i,q,iy⟩⟩

/-- The non-disk alternative gives a nonseparating Jordan curve
entirely in the interior, even if the ambient surface is not orientable. -/
theorem Region.internal_nonseparating_auto (r : Region U)
    (k : IsCompact (closure U)) (n : ¬ IsDiskRegion U) :
    ∃ T : Set S, Jordan T ∧ T ⊆ U ∧ IsPreconnected (closure U \ T) :=
  r.internal_nonseparating k n r.push_closure

end Surface.Epstein
end

#print axioms Surface.Epstein.Region.internal_nonseparating_auto
