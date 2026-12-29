/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.SharpAtlas
@[expose] public section
open Surface Surface.FiniteType Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Teichmuller.Deformation
open SphereQuadratic Surface.Beltrami
open Quasiconformal.AhlforsBers (actualSolution actualSolution_analytic normalizedSolution_joint_continuous)
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}


/-- Every low-complexity marked sphere is rigid. Place the marks inside the
fixed triple before applying normalized Beltrami integration. -/
theorem sphere_subsingleton (fin : P.Finite) (sphere : Nonempty (S ≃ₜ Y))
    (le : P.ncard ≤ 3) : Subsingleton (TeichmullerSpace S P) := by
  obtain ⟨f,hf⟩ := External.positive_marking inferInstance sphere
  have size : (f '' P).ncard ≤ 3 := by rw [ncard_image_of_injective P f.injective]; exact le
  obtain ⟨T,_,sub,c⟩ := Set.exists_superset_ncard_eq (fin.image f) size
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Set.ncard_eq_three.mp c
  obtain ⟨t,dt,tx,ty,tz⟩ := Thurston.Sphere.normalize xy xz yz
  let b := f.trans t
  have pos : PositiveMarking b := positive_of_biholomorph (hf.marked P) t dt (inverse_holomorphic dt)
  have fix (μ : Disk) (p : S) (hp : p ∈ P) : (solution μ).val (b p) = b p := by
    have q := sub (mem_image_of_mem f hp)
    change (solution μ).val (t (f p)) = t (f p)
    rcases q with e|e|e
    · rw [show f p = x from e,tx]; exact (normalized μ).2.2
    · rw [show f p = y from e,ty]; exact (normalized μ).1
    · rw [show f p = z from e,tz]; exact (normalized μ).2.1
  let u : SphereMarking S := ⟨b,pos⟩
  have all (a : TeichmullerSpace S P) : TeichmullerSpace.mk (pos.marked P) = a := by
    obtain ⟨μ,rfl⟩ := Quasiconformal.Tensor.projection_surjective
      (Quasiconformal.Tensor.sphereIntegration u) fin (Or.inl sphere) a
    let v := deform u (Quasiconformal.Tensor.affineDisk μ)
    exact point_eq (P := P) (A := ⟨b,pos⟩) (B := ⟨v.val,v.property⟩)
      (Gardiner.normalized_path b P fix _)
  exact ⟨fun a b => (all a).symm.trans (all b)⟩

omit [CompactSpace S] in
theorem movedLabels_continuousAt {o : LabelOrder P} {x : TeichmullerSpace S P}
    {A : Frame S} {p : Model 0 P} (h : o.Presents A x p) {μ : Coeff} (sm : ‖μ‖ < 1) :
    ContinuousAt (movedLabels o A) μ := by
  apply continuousAt_pi.mpr
  intro i
  apply (actualSolution_analytic μ sm (p i)).continuousAt.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr sm)] with ν hν
  change south ((solution (inDisk ν)).val (A.a (o.l i))) = south ((solutionMap ν).val (p i))
  rw [h.2.2.2.2 i,solution,inDisk_val hν]

set_option maxHeartbeats 800000 in
/-- Following the coefficient ray, a tent with the same label positions
represents the same class. The relative isotopy starts at the given frame. -/
theorem moved_tent {o : LabelOrder P} {x : TeichmullerSpace S P}
    {A : Frame S} {p : Model 0 P} (h : o.Presents A x p) {R : ℝ} (hr : 0 < R)
    (sep : ∀ i j, i ≠ j → R ≤ dist (p i) (p j))
    (h0 : ((0 : ℂ) : Y) ∈ Tent.outside p R) (h1 : ((1 : ℂ) : Y) ∈ Tent.outside p R) :
    ∀ᶠ μ : Coeff in 𝓝 0, sphereProjection P A μ =
      tentPoint A p R (movedLabels o A μ - p) := by
  let d (μ : Coeff) := movedLabels o A μ - p
  have dc : ContinuousAt d 0 := (movedLabels_continuousAt h (by simp)).sub continuousAt_const
  have d0 : d 0 = 0 := by simp [d,moved_origin h]
  have near : ∀ᶠ μ in 𝓝 (0:Coeff), ‖μ‖ < 1 ∧ Tent.size (d μ) < R :=
    (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self (x := (0:Coeff)) one_pos) |>.mono
      (fun _ a => mem_ball_zero_iff.mp a)).and
      ((Tent.cont_size.continuousAt.comp dc).eventually
        (gt_mem_nhds (by simpa [d0,Tent.size] using hr)))
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [Metric.ball_mem_nhds (0:Coeff) rp] with μ m
  let u (t : I) : Coeff := t.val • μ
  have cu : Continuous u := by unfold u; fun_prop
  have sm (t : I) : ‖u t‖ < 1 ∧ Tent.size (d (u t)) < R := by
    apply b
    rw [dist_zero_right]
    unfold u
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (mem_ball_zero_iff.mp m)
  have cD : Continuous (d ∘ u) := continuous_iff_continuousAt.mpr fun t =>
    ((movedLabels_continuousAt h (sm t).1).sub continuousAt_const).comp cu.continuousAt
  have ct : Continuous (fun z : I × S => (moved A (u z.1)).a z.2) := by
    have eq : (fun z : I × S => (moved A (u z.1)).a z.2) =
        (fun z : I × S => (solutionMap (u z.1)).val (A.a z.2)) := by
      funext z
      change (solution (inDisk (u z.1))).val (A.a z.2) = _
      rw [solution,inDisk_val (mem_ball_zero_iff.mpr (sm z.1).1)]
    rw [eq]
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (normalizedSolution_joint_continuous _ (sm z.1).1 (A.a z.2)).comp
      (f := fun z : I × S => (u z.1,A.a z.2)) (by fun_prop)
  have eq := frame_path (o := o) (U := fun t => moved A (u t))
    (V := fun t => tentFrame A p R (d (u t)))
    (fun t => sphereProjection P A (u t)) (fun t => tentPoint A p R (d (u t)))
    (fun t => movedLabels o A (u t))
    (by rw [show u 0 = 0 by simp [u],d0,moved_zero,tent_zero]) ct
    (tent_joint A p R _ cD (fun t => (sm t).2))
    (fun t => moved_spec h _) (fun t => tent_spec h sep h0 h1 (sm t).2)
  rwa [show u 1 = μ by simp [u]] at eq

end Teichmuller.Deformation
end
