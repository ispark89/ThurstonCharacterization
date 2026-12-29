/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexOrientation
public import Foundations.SurfaceTopology.Annulus.AnnulusCollars

@[expose] public section
open Set Function Metric Topology Filter Surface
open Surface.Annulus
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- The two sides of a common circle of two cells furnish its
bicollar by radial parametrizations of the two disks. -/
theorem two_cell_bicollar (D E : IsotopyCell S)
    (seam : frontier D.A = frontier E.A)
    (overlap : D.A ∩ E.A ⊆ frontier D.A ∩ frontier E.A) :
    Bicollar (frontier D.A) := by
  let r := D.rimHomeo.trans ((Homeomorph.setCongr seam).trans E.rimHomeo.symm)
  let k (z : Circle × ℝ) : UnitDisk := ⟨Real.exp (-|z.2|) • z.1.val,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Circle.norm_coe,mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩
  have ck : Continuous k := by
    apply Continuous.subtype_mk
    fun_prop
  have kn (z : Circle × ℝ) : ‖(k z).val‖ = Real.exp (-|z.2|) := by
    change ‖Real.exp (-|z.2|) • z.1.val‖ = _
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Circle.norm_coe,mul_one]
  have kn0 (z : Circle × ℝ) : ‖(k z).val‖ = 1 ↔ z.2 = 0 := by
    rw [kn,← Real.exp_zero]
    exact ⟨fun h => abs_eq_zero.mp (neg_eq_zero.mp (Real.exp_injective h)),
      fun h => by rw [h,abs_zero,neg_zero]⟩
  have k0 (z : Circle) : k (z,0) = ⟨z.val,sphere_subset_closedBall z.property⟩ := by
    apply Subtype.ext
    simp [k]
  let p (z : Circle × ℝ) := (D.e (k z)).val
  let q (z : Circle × ℝ) := (E.e (k (r z.1,z.2))).val
  have cp : Continuous p := continuous_subtypeVal.comp (D.e.continuous.comp ck)
  have cq : Continuous q := continuous_subtypeVal.comp
    (E.e.continuous.comp (ck.comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)))
  have p0 (z : Circle) : p (z,0) = (D.rimHomeo z).val := by
    rw [D.rimHomeo_val]; exact congrArg (fun w => (D.e w).val) (k0 z)
  have q0 (z : Circle) : q (z,0) = (D.rimHomeo z).val := by
    change (E.e (k (r z,0))).val = _
    rw [k0,← E.rimHomeo_val]
    exact congrArg Subtype.val (E.rimHomeo.apply_symm_apply ((Homeomorph.setCongr seam) (D.rimHomeo z)))
  let f : C(Circle × ℝ,S) := ⟨fun z => if z.2 ≤ 0 then p z else q z,
    Continuous.if_le cp cq continuous_snd continuous_const (fun z hz => by
      have eq : z = (z.1,0) := Prod.ext rfl hz
      rw [eq,p0,q0])⟩
  have ki (z w : Circle × ℝ) (h : k z = k w) : z.1 = w.1 ∧ |z.2| = |w.2| := by
    have a := congrArg (fun z : UnitDisk => ‖z.val‖) h
    rw [kn,kn] at a
    have a := neg_inj.mp (Real.exp_injective a)
    have b := congrArg Subtype.val h
    change Real.exp (-|z.2|) • z.1.val = Real.exp (-|w.2|) • w.1.val at b
    rw [a] at b
    exact ⟨Subtype.ext (smul_right_injective ℂ (Real.exp_pos _).ne' b),a⟩
  have fp (z : Circle × ℝ) (h : z.2 ≤ 0) : f z = p z := ite_eq_left h
  have fq (z : Circle × ℝ) (h : ¬ z.2 ≤ 0) : f z = q z := ite_eq_right h
  have cross (z w : Circle × ℝ) (hz : z.2 ≤ 0) (hw : ¬ w.2 ≤ 0) :
      f z ≠ f w := by
    rw [fp z hz,fq w hw]
    intro e
    have m := overlap ⟨(D.e (k z)).property,
      (show q w = (D.e (k z)).val from e.symm) ▸ (E.e (k (r w.1,w.2))).property⟩
    have hE : q w ∈ frontier E.A := e ▸ m.2
    exact hw (le_of_eq ((kn0 (r w.1,w.2)).mp ((E.boundary _).mp hE)))
  refine ⟨f,?_,?_⟩
  · intro z w h
    by_cases hz : z.2 ≤ 0 <;> by_cases hw : w.2 ≤ 0
    · rw [fp z hz,fp w hw] at h
      obtain ⟨a,b⟩ := ki z w (D.e.injective (Subtype.ext h))
      exact Prod.ext a (by rw [abs_of_nonpos hz,abs_of_nonpos hw] at b; linarith)
    · exact (cross z w hz hw h).elim
    · exact (cross w z hw hz h.symm).elim
    · rw [fq z hz,fq w hw] at h
      obtain ⟨a,b⟩ := ki (r z.1,z.2) (r w.1,w.2) (E.e.injective (Subtype.ext h))
      exact Prod.ext (r.injective a) (by
        change |z.2| = |w.2| at b
        rwa [abs_of_pos (lt_of_not_ge hz),abs_of_pos (lt_of_not_ge hw)] at b)
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      change f (z,0) ∈ frontier D.A
      rw [fp (z,0) le_rfl,p0]
      exact (D.rimHomeo z).property
    · intro hx
      obtain ⟨z,hz⟩ := D.rimHomeo.surjective ⟨x,hx⟩
      exact ⟨z,(fp (z,0) le_rfl).trans ((p0 z).trans (congrArg Subtype.val hz))⟩

end Surface.Disk
end
