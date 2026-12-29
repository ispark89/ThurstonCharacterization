/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinSelect
public import Foundations.SurfaceTopology.Epstein.EpsteinCompactJordan
public import Foundations.SurfaceTopology.Epstein.EpsteinSimply
public import Foundations.SurfaceTopology.Epstein.EpsteinLiftCollar
public import Foundations.SurfaceTopology.Epstein.EpsteinComponentCollar
public import Foundations.SurfaceTopology.Epstein.EpsteinTransfer
public import Foundations.SurfaceTopology.Epstein.EpsteinPoleDisk
@[expose] public section
open Surface.Annulus Surface.Bigon Surface.Disk
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W : Set S}


variable [T2Space S] [ChartedSpace Plane S]

theorem Region.bounds_disk (r : Region U) (d : IsDiskRegion U) :
    BoundsDisk (frontier U) := by
  obtain ⟨e⟩ := d
  let k : C(UnitDisk,S) := ⟨Subtype.val ∘ e,continuous_subtypeVal.comp e.continuous⟩
  have inj : Injective k := Subtype.val_injective.comp e.injective
  have eq : range k = closure U := by
    change range (Subtype.val ∘ e) = _
    rw [range_comp,e.surjective.range_eq,image_univ,Subtype.range_val]
  refine ⟨k,inj,(disk_frontier inj).symm.trans ?_⟩
  rw [eq,frontier,closure_closure,r.reg,r.op.frontier_eq]

theorem jordan_disk [SimplyConnectedSpace S] (j : Jordan C) : BoundsDisk C := by
  obtain ⟨U,r,k,h⟩ := compact_jordan j
  exact h ▸ r.bounds_disk (r.disk (regular_simply _) k)

/-- Epstein, Theorem 1.7, for surfaces without boundary. -/
theorem theorem_1_7 [ConnectedSpace S] {u : ℝ → S} (hu : Simple u)
    {x : S} (n : Move ∅ u (fun _ => x)) : BoundsDisk (range u) := by
  obtain ⟨E,t,s,c,a,p,cov,onto⟩ := exists_universal S
  obtain ⟨v,hv,inj,pr⟩ := closed_lift cov onto hu n
  have eq : p '' range v = range u := by rw [← range_comp,pr]
  rw [← eq]
  exact descend_disk cov hv inj (jordan_disk hv.circle)

variable {f g : ℝ → S}

theorem Cut.disk_after_capping (D : Cut S)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g)) :
    BoundsDisk (range (D.beta out)) := by
  have := D.caps.hausdorff
  let := D.componentChartedSpace (D.beta out 0)
  have : PathConnectedSpace (pathComponent (D.beta out 0)) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  obtain ⟨u,hu,_,⟨_,n⟩,push⟩ := D.component_null hf hg free core out
  exact push (theorem_1_7 hu n)

variable [SecondCountableTopology S] [OrientedSurface S]

theorem annulus_of_disjoint (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (bf : Bicollar (range f)) (dis : Disjoint (range f) (range g))
    (essential : ¬ BoundsDisk (range g)) : Cut.Exact f g := by
  have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  obtain ⟨D,core,out⟩ := Cut.exists_avoiding bf cl dis
  exact D.exact_of_disk hf hg free core out essential
    (D.disk_after_capping hf hg free core out)

theorem transverse_after_capping {π : ℂ → S} (cov : IsCoveringMap π)
    (surj : Surjective π) (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (bf : Bicollar (range f)) (bg : Bicollar (range g))
    (cross : CrossesLocally (range f) (range g)) (essential : ¬ BoundsDisk (range g)) :
    CurveIsotopic ∅ (range f) (range g) := by
  apply transverse_isotopy cov surj hf hg free essential bg cross
  rintro u hu h ⟨e,_,eq⟩ dis
  have b := bf.map_injective e.continuous e.injective
  rw [eq] at b
  exact annulus_of_disjoint hu hg h b dis essential

end Surface.Epstein
end

