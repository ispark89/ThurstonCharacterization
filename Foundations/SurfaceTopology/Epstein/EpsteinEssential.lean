/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnulusNeighborhood
public import Foundations.HyperbolicSurfaces.Representatives.SphereCore

/-! # Essentiality and empty disks

Exclude disks missing the marks using radial annuli and the intrinsic
definition of essentiality. For spheres the small-loop obstruction
translates the two-sided marked-point criterion into non-shrinkability. -/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Disk
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W K : Set S}

open scoped unitInterval
open Metric
variable [T2Space S] {P : Set S}

omit [T2Space S] in
private theorem reverse_iso {a b : S ≃ₜ S} (h : SurfaceIsotopicRel a.toContinuousMap b.toContinuousMap P) :
    SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap P := by
  obtain ⟨H,hh⟩ := h
  exact ⟨H.symm,fun t => hh (unitInterval.symm t)⟩

theorem essential_not_shrinkable (h : Surface.FiniteType.Essential P C) : ¬ Surface.FiniteType.Shrinkable P C := by
  by_cases sphere : Nonempty (S ≃ₜ OnePoint ℂ)
  · let e := h.1.some.symm
    have f := walk_simple e
    have r := walk_range e
    have he := (Surface.FiniteType.essential_sphere sphere).mp h
    rw [← r] at he
    rintro ⟨p,s⟩
    obtain ⟨V,op,m,no⟩ := essential_avoids_small sphere.some f he p
    obtain ⟨u,i,sub⟩ := s V (op.mem_nhds m)
    have g : Simple (u ∘ walk e) :=
      ⟨u.continuous.comp f.cont, f.period.comp u, fun a b eq => f.inj a b (u.injective eq)⟩
    have j : CurveIsotopic P (range (walk e)) (range (u ∘ walk e)) :=
      ⟨u,reverse_iso i,(range_comp u (walk e)).symm⟩
    apply no _ (of_iso f g (fun t => disjoint_left.mp he.2.1 (mem_range_self t)) j)
    rw [range_comp,r]
    exact image_subset_iff.mpr sub
  exact ((Surface.FiniteType.essential_other sphere).mp h).2.2

variable [ChartedSpace Plane S]

/-- An unmarked embedded disk gives an isotopy of its boundary to a
circle in any prescribed neighborhood of its center. -/
theorem disk_shrinkable (cl : IsClosed P) {k : C(UnitDisk,S)}
    (ki : Injective k) (safe : Disjoint (range k) P) :
    Surface.FiniteType.Shrinkable P (k '' {z | ‖z.val‖ = 1}) := by
  let o : UnitDisk := ⟨0,mem_closedBall_self zero_le_one⟩
  refine ⟨k o,fun V hv => ?_⟩
  obtain ⟨δ,pos,inc⟩ := Metric.mem_nhds_iff.mp (k.continuous.continuousAt.preimage_mem_nhds hv)
  let a := min (δ/2) (1/2)
  have ap : 0 < a := lt_min (by linarith) (by norm_num)
  have small : a < δ := (min_le_left _ _).trans_lt (by linarith)
  have ao : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ρ (t : I) : ℝ := a + (1-a)*t.val
  have pr (t) : 0 < ρ t := add_pos_of_pos_of_nonneg ap
    (mul_nonneg (sub_nonneg.mpr ao.le) t.property.1)
  have le (t) : ρ t ≤ 1 := by
    unfold ρ
    nlinarith [t.property.2]
  let R (z : Circle × I) := ρ z.2 • (z.1 : ℂ)
  have normR (z) : ‖R z‖ = ρ z.2 := by
    unfold R
    rw [norm_smul,Real.norm_of_nonneg (pr _).le,Circle.norm_coe,mul_one]
  let r (z : Circle × I) : UnitDisk := ⟨R z,by
    rw [mem_closedBall,dist_zero_right,normR]
    exact le _⟩
  have cr : Continuous r := (show Continuous R by unfold R ρ; fun_prop).subtype_mk _
  have ir : Injective r := by
    intro z w h
    have eq : R z = R w := congrArg Subtype.val h
    have d := congrArg norm eq
    rw [normR,normR] at d
    have t : z.2 = w.2 :=
      Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr ao.ne') (add_left_cancel d))
    unfold R at eq
    rw [t] at eq
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ (pr _).ne' eq)) t
  let e := ((k.continuous.comp cr).isClosedEmbedding (ki.comp ir)).isEmbedding.toHomeomorph
  have avoid : Disjoint (range (k ∘ r)) P := safe.mono_left (range_comp_subset_range _ _)
  have out : annulusLevel e 1 = k '' {z | ‖z.val‖ = 1} := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨r (z,1),by change ‖R (z,1)‖ = 1; rw [normR]; simp [ρ],rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      let w : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩
      refine ⟨w,congrArg k (show r (w,1) = z from Subtype.ext ?_)⟩
      change ρ 1 • z.val = z.val
      simp [ρ]
  have smallIn : annulusLevel e 0 ⊆ V := by
    rintro _ ⟨z,rfl⟩
    apply inc (show r (z,0) ∈ ball o δ from ?_)
    rw [mem_ball]
    change dist (R (z,0)) 0 < δ
    rw [dist_zero_right,normR]
    simpa [ρ] using small
  obtain ⟨u,i,eq⟩ := (surface_annulus_boundary_isotopic_general e cl avoid).symm
  exact ⟨u,reverse_iso i,image_subset_iff.mp (by rw [←out,eq]; exact smallIn)⟩

theorem essential_no_disk (cl : IsClosed P) (h : Surface.FiniteType.Essential P C)
    (i : CurveIsotopic P C A) :
    ¬ ∃ k : C(UnitDisk,S), Injective k ∧ k '' {z | ‖z.val‖ = 1} = A ∧ Disjoint (range k) P := by
  rintro ⟨k,ki,rfl,safe⟩
  apply essential_not_shrinkable h
  obtain ⟨p,s⟩ := disk_shrinkable cl ki safe
  refine ⟨p,fun V hv => ?_⟩
  obtain ⟨u,iu,sub⟩ := s V hv
  obtain ⟨v,iv,eq⟩ := i.trans (show CurveIsotopic P _ (u '' (k '' {z | ‖z.val‖ = 1}))
    from ⟨u,reverse_iso iu,rfl⟩)
  exact ⟨v,reverse_iso iv,image_subset_iff.mp (by rw [eq]; exact image_subset_iff.mpr sub)⟩

end Surface.Epstein
end

#print axioms Surface.Epstein.essential_no_disk
