/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.PlanarReturnDisk
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # Jordan domains in a single coordinate neighborhood -/

@[expose] public section
open Surface.Bigon Surface.Disk
open Set Function Topology Metric Surface Thurston Thurston.Sphere
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S]

/-- A regular open Jordan domain with compact closure inside a plane chart. -/
structure Round (D : Set S) : Prop where
  op : IsOpen D
  compact : IsCompact (closure D)
  regular : interior (closure D) = D
  rim : Nonempty (↥(frontier D) ≃ₜ Circle)
  chart : ∃ f : ℂ → S, IsOpenEmbedding f ∧ closure D ⊆ range f

variable [T2Space S]

/-- Compactness keeps the closure and frontier from acquiring any new
points at the edge of the chart. -/
private theorem chart_closure {f : ℂ → S} (ef : IsOpenEmbedding f)
    {V : Set ℂ} (k : IsCompact (closure V)) :
    f '' closure V = closure (f '' V) ∧ f '' frontier V = frontier (f '' V) := by
  have eq : f '' closure V = closure (f '' V) :=
    Subset.antisymm (image_closure_subset_closure_image ef.continuous)
      (closure_minimal (image_mono subset_closure) (k.image ef.continuous).isClosed)
  refine ⟨eq,?_⟩
  have sub : frontier (f '' V) ⊆ range f :=
    frontier_subset_closure.trans (eq.symm.subset.trans (image_subset_range _ _))
  calc
    _ = f '' (f ⁻¹' frontier (f '' V)) := by
      rw [ef.isOpenMap.preimage_frontier_eq_frontier_preimage ef.continuous,
        preimage_image_eq _ ef.injective]
    _ = _ := image_preimage_eq_of_subset sub

theorem round_basis [ChartedSpace Plane S] {x : S} {V : Set S} (v : V ∈ 𝓝 x) :
    ∃ D, Round D ∧ x ∈ D ∧ closure D ⊆ V := by
  let d := (chartAt Plane x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have src : x ∈ d.source := mem_chart_source Plane x
  have tgt := d.map_source src
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (d.open_target.mem_nhds tgt)
      ((d.continuousAt_symm tgt).preimage_mem_nhds (t := V) (by rwa [d.left_inv src])))
  let b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (d x) r
  have m (z : ℂ) : b z ∈ d.target ∩ d.symm ⁻¹' V := by
    apply s
    rw [← OpenPartialHomeomorph.univBall_target (d x) hr]
    exact b.map_source (by simp [b])
  let f := b.trans d.symm
  have ef : IsOpenEmbedding f := f.isOpenEmbedding
    (eq_univ_of_forall (fun z => ⟨by simp [b],(m z).1⟩))
  have fx : f 0 = x := by
    change d.symm (OpenPartialHomeomorph.univBall (d x) r 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero,d.left_inv src]
  let B := ball (0:ℂ) 1
  have k : IsCompact (closure B) := by
    rw [show B = ball (0:ℂ) 1 from rfl,closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  obtain ⟨cl,fr⟩ := chart_closure ef k
  have rg : closure (f '' B) ⊆ range f := cl.symm.subset.trans (image_subset_range _ _)
  refine ⟨f '' B,⟨ef.isOpenMap _ isOpen_ball,cl ▸ k.image ef.continuous,?_,?_,⟨f,ef,rg⟩⟩,
    ⟨0,mem_ball_self one_pos,fx⟩,?_⟩
  · calc
      _ = f '' (f ⁻¹' interior (closure (f '' B))) :=
        (image_preimage_eq_of_subset (interior_subset.trans rg)).symm
      _ = f '' B := by
        rw [ef.isOpenMap.preimage_interior_eq_interior_preimage ef.continuous,← cl,
          preimage_image_eq _ ef.injective]
        unfold B
        rw [closure_ball _ one_ne_zero,interior_closedBall _ one_ne_zero]
  · unfold B at fr
    rw [frontier_ball _ one_ne_zero] at fr
    exact ⟨((ef.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr fr)).symm⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := rg hy
    exact (m z).2

/-- Transport to the sphere within the given chart and apply the
closed Jordan disk theorem there. -/
theorem disk_of_inside {U : Set S} (o : IsOpen U) (c : IsConnected U)
    (rim : Nonempty (↥(frontier U) ≃ₜ Circle)) (k : IsCompact (closure U))
    {f : ℂ → S} (ef : IsOpenEmbedding f) (sub : closure U ⊆ range f) :
    Nonempty (UnitDisk ≃ₜ ↥(closure U)) := by
  let V := f ⁻¹' U
  have eq : f '' V = U := image_preimage_eq_of_subset (subset_closure.trans sub)
  have cv : IsConnected V := by
    rw [isConnected_iff_connectedSpace,(ef.isEmbedding.homeomorphImage V).connectedSpace_iff,
      ← isConnected_iff_connectedSpace,eq]
    exact c
  have kv : IsCompact (closure V) := by
    rw [ef.isEmbedding.isCompact_iff,show V = f ⁻¹' U from rfl,
      ← ef.isOpenMap.preimage_closure_eq_closure_preimage ef.continuous,
      image_preimage_eq_of_subset sub]
    exact k
  obtain ⟨cl,fr⟩ := chart_closure ef kv
  rw [eq] at cl fr
  have j : IsOpenEmbedding (OnePoint.some : ℂ → Y) := OnePoint.isOpenEmbedding_coe
  obtain ⟨cl',fr'⟩ := chart_closure j kv
  have h : Nonempty (↥(frontier (OnePoint.some '' V)) ≃ₜ Circle) :=
    ⟨((j.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr fr')).symm.trans
      (((ef.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr fr)).trans rim.some)⟩
  obtain ⟨e,_⟩ := sphere_domain_disk (j.isOpenMap _ (o.preimage ef.continuous))
    (cv.image _ j.continuous.continuousOn) h
  exact ⟨e.trans (((j.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr cl')).symm.trans
    ((ef.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr cl)))⟩

end Surface.Epstein
end
