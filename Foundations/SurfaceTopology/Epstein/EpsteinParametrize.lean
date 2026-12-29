/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRelative
public import Foundations.SurfaceTopology.Epstein.EpsteinReparam
public import Foundations.SurfaceTopology.Epstein.EpsteinChangeParam

@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  {f g : ℝ → S} {P : Set S}

/-- Keep the given parametrizations in the open component of the homotopy. -/
theorem move_restriction (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (free : Move P f g) :
    ∃ U : Set S, IsOpen U ∧ IsConnected U ∧ U ⊆ Pᶜ ∧
      ∃ u v : ℝ → U, Simple u ∧ Simple v ∧ Move ∅ u v ∧
        Subtype.val ∘ u = f ∧ Subtype.val ∘ v = g := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,unitInterval.zero_mem⟩)
  obtain ⟨H,away,loop,first,last⟩ := free
  let U := pathComponentIn Pᶜ (H (0,0))
  have sub : range H ⊆ U :=
    (isPathConnected_range H.continuous).subset_pathComponentIn (mem_range_self _)
      (by rintro _ ⟨z,rfl⟩; exact away z)
  have freeU : Free Uᶜ f g :=
    free_iff.mpr (Or.inl ⟨H,fun z h => h (sub (mem_range_self z)),loop,first,last⟩)
  let u : ℝ → U := fun t => ⟨f t,not_not.mp (freeU.avoid hf.period t)⟩
  let v : ℝ → U := fun t => ⟨g t,not_not.mp
    ((freeU.symm hf.period hg.period).avoid hg.period t)⟩
  have hu : Simple u := ⟨hf.cont.subtype_mk _,fun t => Subtype.ext (hf.period t),
    fun s t h => hf.inj s t (congrArg Subtype.val h)⟩
  have hv : Simple v := ⟨hg.cont.subtype_mk _,fun t => Subtype.ext (hg.period t),
    fun s t h => hg.inj s t (congrArg Subtype.val h)⟩
  let K : C(I × I,U) :=
    ⟨fun z => ⟨H z,sub (mem_range_self z)⟩,H.continuous.subtype_mk _⟩
  have h0 : H (0,0) ∈ Pᶜ := away (0,0)
  exact ⟨U,cl.isOpen_compl.pathComponentIn _,(isPathConnected_pathComponentIn h0).isConnected,
    pathComponentIn_subset,u,v,hu,hv,⟨K,fun _ => notMem_empty _,
      fun t => Subtype.ext (loop t),fun t => Subtype.ext (first t),
      fun t => Subtype.ext (last t)⟩,rfl,rfl⟩

variable [T2Space S] [SecondCountableTopology S] [OrientedSurface S]

/-- Correct the terminal parametrization by a second ambient isotopy
supported in a collar. -/
theorem match_parameter [ConnectedSpace S] (hf : Simple f) (hg : Simple g) (mv : Move ∅ f g)
    (n : ¬ Move ∅ f (fun t => f (-t))) :
    ∃ K : Set S, IsCompact K ∧ ∃ a : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap Kᶜ ∧
        ∀ t, a (f t) = g t := by
  obtain ⟨K,k,a,i,e⟩ := baer_epstein_all hf hg (free_iff.mpr (Or.inl mv))
  have af : Simple (a ∘ f) :=
    ⟨a.continuous.comp hf.cont, hf.period.comp a,fun s t eq => hf.inj s t (a.injective eq)⟩
  have am : Move ∅ f (a ∘ f) := by
    obtain ⟨H,_⟩ := i
    refine ⟨⟨fun z => H (z.1,f (z.2:ℝ)),H.continuous.comp
      (continuous_fst.prodMk (hf.cont.comp (continuous_subtypeVal.comp continuous_snd)))⟩,
      fun _ => notMem_empty _,?_,fun s => H.apply_zero _,fun s => H.apply_one _⟩
    exact fun t => congrArg (fun x => H (t,x)) hf.period.eq.symm
  obtain ⟨u,inc,cu,l,eq⟩ := change_param af hg ((range_comp _ _).trans e)
    (am.symm.trans mv) (no_reverse_image a n)
  obtain ⟨L,c,b,j,r⟩ := reparam_isotopy af (oriented_bicollar af) inc cu l
  have ix := i.mono (compl_subset_compl.mpr (show K ⊆ K ∪ L from subset_union_left))
  have jx := j.mono (compl_subset_compl.mpr (show L ⊆ K ∪ L from subset_union_right))
  exact ⟨K ∪ L,k.union c,a.trans b,jx.trans (ix.postcomp b),fun t => (r t).trans (eq t).symm⟩

end Surface.Epstein
end

