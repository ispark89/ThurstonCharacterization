/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Isotopy.AlexanderTrick

@[expose] public section
/-! # Relative Alexander trick on closed disks

A disk-supported homeomorphism can fix marked points on its boundary
and one distinguished marked interior point. This module is independent
of the global Schoenflies and bigon constructions. -/
open Set Function Surface Thurston Topology Complex Surface.Isotopy Surface.Curves
open scoped unitInterval
noncomputable section
namespace Surface.Disk

abbrev UnitDisk := Metric.closedBall (0:ℂ) 1

def diskCenter : UnitDisk := ⟨0,Metric.mem_closedBall_self zero_le_one⟩

/-- Alexander's trick on a closed disk in any Hausdorff ambient
space, relative to the complement of the disk and the marked set. -/
theorem disk_supported_isotopy_relative {S : Type} [TopologicalSpace S] [T2Space S]
    {A P : Set S} (e : UnitDisk ≃ₜ A)
    (bd : ∀ z : UnitDisk, (e z).val ∈ frontier A → ‖z.val‖ = 1)
    (f : UnitDisk ≃ₜ UnitDisk)
    (fix : ∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z)
    (marked : ∀ x : A, x.val ∈ P → x.val ∈ frontier A ∨ e.symm x = diskCenter)
    (centerFix : (e diskCenter).val ∈ P → f diskCenter = diskCenter) :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap P ∧
      (∀ z : UnitDisk, u (e z).val = (e (f z)).val) ∧ ∀ x ∉ A, u x = x := by
  obtain ⟨g,hg,out⟩ := extend_closed_homeomorph (A := UnitDisk) Metric.isClosed_closedBall f
    (fun z h => fix z (mem_sphere_zero_iff_norm.mp ((frontier_closedBall (0:ℂ) one_ne_zero) ▸ h)))
  have gf (z : ℂ) (hz : 1 ≤ ‖z‖) : g z = z := by
    by_cases h : z ∈ UnitDisk
    · have le : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using h
      rw [hg ⟨z,h⟩,fix _ (le_antisymm le hz)]
    · exact out z h
  obtain ⟨H,start,last,off,homeo,center⟩ := alexander_plane_relative_center g gf
  have mem (t : I) (z : UnitDisk) : H (t,z.val) ∈ UnitDisk := by
    by_contra h
    have le : 1 < ‖H (t,z.val)‖ := by
      change H (t,z.val) ∉ Metric.closedBall (0:ℂ) 1 at h
      simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using h
    have eq := (homeo t).injective (off t (H (t,z.val)) (t.property.2.trans le.le))
    exact h (eq.symm ▸ z.property)
  let K (z : I × UnitDisk) : UnitDisk := ⟨H (z.1,z.2.val),mem z.1 z.2⟩
  have ck : Continuous K := (H.continuous.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  have kh (t : I) : IsHomeomorph (fun z => K (t,z)) := by
    have inj : Injective (fun z => K (t,z)) := fun x y h =>
      Subtype.ext ((homeo t).injective (congrArg Subtype.val h))
    have sur : Surjective (fun z => K (t,z)) := by
      intro y
      obtain ⟨z,hz⟩ := (homeo t).surjective y.val
      have zm : z ∈ UnitDisk := by
        by_contra nope
        have le : 1 < ‖z‖ := by
          change z ∉ Metric.closedBall (0:ℂ) 1 at nope
          simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using nope
        exact nope ((off t z (t.property.2.trans le.le)).symm.trans hz ▸ y.property)
      exact ⟨⟨z,zm⟩,Subtype.ext hz⟩
    let E := Equiv.ofBijective (fun z => K (t,z)) ⟨inj,sur⟩
    have cE : Continuous E := ck.comp (continuous_const.prodMk continuous_id)
    exact cE.homeoOfEquivCompactToT2.isHomeomorph
  let L (z : I × A) := e (K (z.1,e.symm z.2))
  have cL : Continuous L := e.continuous.comp (ck.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  have l0 (z : A) : L (0,z) = z := by
    have eq : K (0,e.symm z) = e.symm z := Subtype.ext (start _)
    rw [show L (0,z) = e (K (0,e.symm z)) from rfl,eq,e.apply_symm_apply]
  have lh (t : I) : IsHomeomorph (fun z => L (t,z)) :=
    e.isHomeomorph.comp ((kh t).comp e.symm.isHomeomorph)
  have lfix (t : I) (z : A) (hz : z.val ∈ frontier A) : L (t,z) = z := by
    have norm' := bd (e.symm z) (by rwa [e.apply_symm_apply])
    have eq : K (t,e.symm z) = e.symm z := Subtype.ext
      (off t _ (norm'.symm ▸ t.property.2))
    rw [show L (t,z) = e (K (t,e.symm z)) from rfl,eq,e.apply_symm_apply]
  have cl : IsClosed A := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  have lmarked (t : I) (z : A) (hz : z.val ∈ P) : L (t,z) = z := by
    rcases marked z hz with hf|hf
    · exact lfix t z hf
    · have ez : e diskCenter = z := by rw [← hf,e.apply_symm_apply]
      have f0 : f diskCenter = diskCenter := centerFix (by rwa [ez])
      have g0 : g 0 = 0 := by
        change g diskCenter.val = diskCenter.val
        rw [hg diskCenter,f0]
      have k0 : K (t,diskCenter) = diskCenter := Subtype.ext (center g0 t)
      rw [show L (t,z) = e (K (t,e.symm z)) from rfl,hf,k0,ez]
  obtain ⟨u,iso,eq,away⟩ := extend_supported_isotopy_relative cl ⟨L,cL⟩ l0 lh lfix lmarked
  refine ⟨u,iso,?_ ,away⟩
  intro z
  have k1 : K (1,z) = f z := Subtype.ext ((last z.val).trans (hg z))
  rw [eq]
  change (L (1,e z)).val = _
  rw [show L (1,e z) = e (K (1,e.symm (e z))) from rfl,e.symm_apply_apply,k1]


/-- The previous unmarked-disk extension is a special case. -/
theorem disk_supported_isotopy {S : Type} [TopologicalSpace S] [T2Space S]
    {A P : Set S} (e : UnitDisk ≃ₜ A) (av : Disjoint A P)
    (bd : ∀ z : UnitDisk, (e z).val ∈ frontier A → ‖z.val‖ = 1)
    (f : UnitDisk ≃ₜ UnitDisk)
    (fix : ∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap P ∧
      (∀ z : UnitDisk, u (e z).val = (e (f z)).val) ∧ ∀ x ∉ A, u x = x :=
  disk_supported_isotopy_relative e bd f fix
    (fun x hx => False.elim (disjoint_left.mp av x.property hx))
    (fun hx => False.elim (disjoint_left.mp av (e diskCenter).property hx))

end Surface.Disk
end
