/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SphereCut
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section
open Surface.Separation Surface.Curves
/-! # A neighborhood for a closed cap

View the exterior as an open disk. Shrinking that disk slightly to a
closed disk keeps all the forbidden points in its interior. Its complement
is the required neighborhood.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
noncomputable section
namespace Surface.Bigon
open Pants
variable {D T U V P : Set Y} {p k : Y}

/-- The exterior of the closed cap is the Jordan side based at any point
in the exterior. -/
theorem _root_.Surface.Separation.SphereCut.exterior (c : SphereCut D p T U V) (hk : k ∉ closure U) :
    (closure U)ᶜ = side (frontier U) k := by
  obtain ⟨x,hx⟩ := c.connected_left.nonempty
  have split (z : Y) : side (frontier U) z ⊆ U ∪ (closure U)ᶜ := by
    intro t ht
    by_cases e : t ∈ closure U
    · exact Or.inl (by by_contra n; exact side_sub _ _ ht ⟨e,fun i => n (interior_subset i)⟩)
    · exact Or.inr e
  have xf : x ∈ (frontier U)ᶜ := fun m => m.2 (c.open_left.interior_eq.symm ▸ hx)
  have kf : k ∈ (frontier U)ᶜ := fun m => hk m.1
  have dis : Disjoint U (closure U)ᶜ :=
    disjoint_left.mpr (fun _ h h' => h' (subset_closure h))
  have inside : side (frontier U) x ⊆ U :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      c.open_left isClosed_closure.isOpen_compl dis (split x) ⟨x,mem_connectedComponentIn xf,hx⟩
  apply Set.Subset.antisymm
  · intro y hy
    exact two_of_circle c.circle_left xf kf (fun m => hy m.1)
      (fun m => hk (subset_closure (inside m))) (fun m => hy (subset_closure (inside m)))
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      isClosed_closure.isOpen_compl c.open_left dis.symm
      ((split k).trans (union_comm _ _).subset) ⟨k,mem_connectedComponentIn kf,hk⟩

/-- One can enlarge a closed cap to an open neighborhood with connected
complement, staying clear of a closed set and a chosen exterior point. -/
theorem _root_.Surface.Separation.SphereCut.neighborhood (c : SphereCut D p T U V) (cl : IsClosed P)
    (av : Disjoint (closure U) P) (hk : k ∉ closure U) :
    ∃ N : Set Y, IsOpen N ∧ closure U ⊆ N ∧ IsPreconnected Nᶜ ∧ k ∉ N ∧ Disjoint N P := by
  have kf : k ∈ (frontier U)ᶜ := fun m => hk m.1
  obtain ⟨f,cf,_,inj,disk,_⟩ := side_disk_chart c.circle_left kf
  rw [← c.exterior hk] at disk
  have sub : insert k P ⊆ f '' Metric.ball (0:ℂ) 1 := by
    rw [disk]
    exact insert_subset hk (disjoint_right.mp av)
  have small : f ⁻¹' insert k P ⊆ Metric.ball (0:ℂ) 1 := by
    intro z hz
    obtain ⟨w,hw,eq⟩ := sub hz
    exact inj eq ▸ hw
  obtain ⟨r,hr,subr⟩ := exists_pos_lt_subset_ball zero_lt_one ((cl.insert k).preimage cf) small
  let K := f '' Metric.closedBall (0:ℂ) r
  have clo : IsClosed K := ((isCompact_closedBall _ _).image cf).isClosed
  have con : IsPreconnected K :=
    (convex_closedBall (0:ℂ) r).isPreconnected.image f cf.continuousOn
  have inc : insert k P ⊆ K := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := sub hy
    exact ⟨w,Metric.ball_subset_closedBall (subr hy),rfl⟩
  have away : K ⊆ (closure U)ᶜ :=
    (image_mono (Metric.closedBall_subset_ball hr.2)).trans disk.subset
  exact ⟨Kᶜ,clo.isOpen_compl,fun _ h m => away m h,by simpa using con,
    fun h => h (inc (mem_insert _ _)),
    disjoint_left.mpr (fun _ h m => h (inc (mem_insert_of_mem _ m)))⟩

end Surface.Bigon
end
