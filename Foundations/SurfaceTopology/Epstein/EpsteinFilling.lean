/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBridge
public import Foundations.SurfaceTopology.Separation.ReturnLog
public import Foundations.SurfaceTopology.Curves.EssentialHomotopy
/-!
A local form of the disk step. The support of a contraction may have holes.
-/
@[expose] public section
open Surface.Separation
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
open Pants
variable {X : Type} [TopologicalSpace X] {u : ℝ → X}

/-- A planar null homotopy contains an entire Jordan side. -/
theorem side_in_filling {A : Set Y} {f : ℝ → Y} (hf : Simple f)
    {x : Y} (null : Move Aᶜ f (fun _ => x)) :
    ∃ r ∈ (range f)ᶜ, side (range f) r ∪ range f ⊆ A := by
  have free : Free Aᶜ f (fun _ => x) := free_iff.mpr (Or.inl null)
  have sub : range f ⊆ A := by
    rintro _ ⟨t,rfl⟩
    exact not_not.mp (free.avoid hf.period t)
  have hx : x ∈ A := by
    obtain ⟨H,av,_,_,last⟩ := null
    rw [← show H (1,0) = x from last 0]
    exact not_not.mp (av _)
  obtain ⟨a,ha,b,hb,sep⟩ := separation_of_sphere (Homeomorph.refl _) ∅ _ hf.circle
    (disjoint_empty _)
  change b ∉ side (range f) a at sep
  by_cases l : side (range f) a ⊆ A
  · exact ⟨a,ha,union_subset l sub⟩
  by_cases r : side (range f) b ⊆ A
  · exact ⟨b,hb,union_subset r sub⟩
  obtain ⟨p,hp,np⟩ := not_subset.mp l
  obtain ⟨q,hq,nq⟩ := not_subset.mp r
  have diff : q ∉ side (range f) p := by
    intro h
    rw [← show side (range f) a = side (range f) p from connectedComponentIn_eq hp] at h
    exact sep ((same h hq) ▸ mem_connectedComponentIn hb)
  obtain ⟨e,eq,ep,eq'⟩ := round_sphere_poles hf.circle (side_sub _ _ hp) (side_sub _ _ hq) diff
  let F : Y → ℂ := south ∘ e
  have src {z} (hz : z ∈ A) : e z ∈ south.source := by
    rw [south_source]
    exact fun m => np (e.injective ((show e z = ∞ from m).trans ep.symm) ▸ hz)
  have cf : ContinuousOn F A := south.continuousOn.comp e.continuous.continuousOn (fun _ => src)
  have nf (z) (hz : z ∈ A) : F z ≠ 0 := by
    intro ze
    have hq' : e q ∈ south.source := by rw [eq',south_source]; exact OnePoint.coe_ne_infty _
    apply nq
    have t : z = q := e.injective (south.injOn (src hz) hq' (by rw [eq',south_coe]; exact ze))
    exact t ▸ hz
  obtain ⟨v,hv⟩ := free.small_log hf F (by simpa using cf)
    (fun z hz => nf z (not_not.mp hz)) (F x) (nf x hx) (by simp [nf x hx])
  have cl : IsClosedEmbedding (Subtype.val : range f → Y) :=
    (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace).isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨V,hV⟩ := ContinuousMap.exists_extension' cl v
  exfalso
  apply no_round_log e eq V V.continuous.continuousOn
  intro z hz
  rw [show V z = v ⟨z,hz⟩ from congrFun hV ⟨z,hz⟩]
  exact hv _

theorem null_in_sphere {j : X → Y} (hj : IsEmbedding j)
    (hu : Simple u) {x : X} (h : Move ∅ u (fun _ => x)) :
    BoundsDisk (range u) := by
  have : Nonempty X := ⟨x⟩
  have sim : Simple (j ∘ u) := ⟨hj.continuous.comp hu.cont,hu.period.comp j,
    fun s t e => hu.inj s t (hj.injective e)⟩
  obtain ⟨H,_,loop,first,last⟩ := h
  obtain ⟨r,hr,sub⟩ := side_in_filling (A:=range j) sim (x:=j x)
    ⟨⟨j ∘ H,hj.continuous.comp H.continuous⟩,fun z hz => hz (mem_range_self _),
      fun t => congrArg j (loop t),fun t => congrArg j (first t),fun t => congrArg j (last t)⟩
  have inv : LeftInverse (invFun j) j := leftInverse_invFun hj.injective
  have cv : ContinuousOn (invFun j) (range j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply hj.continuous_iff.mpr
    exact continuous_subtypeVal.congr (by rintro ⟨_,x,rfl⟩; exact (congrArg j (inv x)).symm)
  have eq : invFun j '' range (j ∘ u) = range u := by
    rw [← range_comp,← comp_assoc,inv.comp_eq_id,id_comp]
  rw [← eq]
  apply disk_side cv _ sim.circle hr sub
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
  rw [inv a,inv b] at e
  exact congrArg j e
end Surface.Epstein
end
