/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.AdmissibleEnergy
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
/-! # Localization by smooth cutoffs -/
open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace Surface.Weyl
variable {D s : Set ℂ} {u v : ℂ → ℂ} {a z : ℂ}

theorem zero_off (h : z ∉ tsupport u) : u z = 0 ∧ fderiv ℝ u z = 0 := by
  have e := notMem_tsupport_iff_eventuallyEq.mp h
  exact ⟨e.self_of_nhds, (e.fderiv_eq (𝕜 := ℝ)).trans (by rw [fderiv_zero]; rfl)⟩

theorem Admissible.congr (op : IsOpen D) (hu : Admissible D u) (e : EqOn v u D) :
    Admissible D v := by
  refine ⟨hu.1.congr e,?_,?_⟩
  · filter_upwards [hu.2.1] with z hz
    exact fun h => (hz h).congr_of_eventuallyEq ((op.eventually_mem h).mono fun _ m => e m)
  intro s cp sub a ha
  obtain ⟨δ,d,inc⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨C,bd⟩ := hu.2.2 s cp sub a ha
  refine ⟨C,?_⟩
  filter_upwards [bd,step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds d)]
    with n hn lt
  apply le_trans _ hn
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
  have hz' : z + step n • a ∈ D := by
    apply inc
    apply mem_cthickening_of_dist_le _ _ _ _ hz
    rw [add_comm z,dist_add_self_left,norm_smul,ha,mul_one,Real.norm_of_nonneg (step_pos n).le]
    exact lt.le
  simp only [diff,e hz',e (sub hz)]

/-- When the support is compactly contained in the domain, eventual differences
can all be integrated over the same compact subdomain. -/
theorem Admissible.globalize (op : IsOpen D) (hu : Admissible D u)
    (cu : HasCompactSupport u) (su : tsupport u ⊆ D) :
    Continuous u ∧ (∀ᵐ z, DifferentiableAt ℝ u z) ∧ Energy u := by
  have cont : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z ∈ tsupport u
    · exact hu.1.continuousAt (op.mem_nhds (su h))
    · exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
  refine ⟨cont,?_,?_⟩
  · filter_upwards [hu.2.1] with z hz
    by_cases h : z ∈ tsupport u
    · exact hz (su h)
    · exact (differentiableAt_const _).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp h)
  intro a ha
  obtain ⟨δ,d,inc⟩ := cu.isCompact.exists_cthickening_subset_open op su
  let t := cthickening δ (tsupport u)
  obtain ⟨C,bd⟩ := hu.2.2 t cu.isCompact.cthickening inc a ha
  refine ⟨C,?_⟩
  have hu2 : MemLp u 2 (volume : Measure ℂ) := cont.memLp_of_hasCompactSupport cu
  filter_upwards [bd,step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds d)]
    with n hn lt
  refine ⟨diff_memLp hu2 a n,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hn
  · exact hn
  · intro z hz
    have a0 : z ∉ tsupport u := fun h => hz (self_subset_cthickening _ h)
    have b0 : z + step n • a ∉ tsupport u := by
      intro h
      apply hz
      apply mem_cthickening_of_dist_le _ _ _ _ h
      rw [add_comm z, dist_add_self_right, norm_smul, ha, mul_one,
        Real.norm_of_nonneg (step_pos n).le]
      exact lt.le
    simp only [diff,(zero_off a0).1,(zero_off b0).1,sub_zero,mul_zero,norm_zero,zero_pow two_ne_zero]

/-- A global map matching u on a neighborhood of s. -/
theorem Admissible.cutoff (op : IsOpen D) (hu : Admissible D u)
    (cp : IsCompact s) (sub : s ⊆ D) :
    ∃ g : ℂ → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∀ᵐ z, DifferentiableAt ℝ g z) ∧ Energy g ∧ ∀ z ∈ s, g =ᶠ[𝓝 z] u := by
  obtain ⟨U,hU,sU,Ud,cU⟩ := exists_open_between_and_isCompact_closure cp op sub
  obtain ⟨V,hV,sV,Vu,_⟩ := exists_open_between_and_isCompact_closure cp hU sU
  obtain ⟨f,hf,_,supp,e⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hU isClosed_closure Vu
  let χ (z : ℂ) := (f z : ℂ)
  have c : ContDiff ℝ 1 χ := Complex.ofRealCLM.contDiff.comp hf
  have subχ : tsupport χ ⊆ closure U := by
    apply closure_mono
    rw [← supp]
    intro z hz
    exact fun h => hz (by simp [χ, show f z = 0 from h])
  let g (z : ℂ) := χ z * u z
  have sg : tsupport g ⊆ closure U := tsupport_mul_subset_left.trans subχ
  have cg : HasCompactSupport g := cU.of_isClosed_subset (isClosed_tsupport g) sg
  have ag : Admissible D g := (Admissible.smooth op c).mul op hu
  obtain ⟨c',d',e'⟩ := ag.globalize op cg (sg.trans Ud)
  refine ⟨g,c',cg,d',e',?_⟩
  intro z hz
  filter_upwards [hV.eventually_mem (sV hz)] with w hw
  simp [g,χ,(e w).mp (subset_closure hw)]

theorem Admissible.memLp (op : IsOpen D) (hu : Admissible D u)
    (cp : IsCompact s) (sub : s ⊆ D) (ha : ‖a‖ = 1) :
    MemLp (fun z => fderiv ℝ u z a) 2 (volume.restrict s) := by
  obtain ⟨g,c,_,d,e,eq⟩ := hu.cutoff op cp sub
  refine (memLp_congr_ae ?_).mp ((e.memLp c d ha).restrict s)
  filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L a) (eq z hz).fderiv_eq

theorem Admissible.stokes (op : IsOpen D) (hu : Admissible D u) (hv : Admissible D v)
    (cv : HasCompactSupport v) (sv : tsupport v ⊆ D) :
    (∫ z in D, fderiv ℝ u z 1 * fderiv ℝ v z Complex.I) =
      ∫ z in D, fderiv ℝ u z Complex.I * fderiv ℝ v z 1 := by
  obtain ⟨g,c,s,d,e,eq⟩ := hu.cutoff op cv.isCompact sv
  obtain ⟨c',d',e'⟩ := hv.globalize op cv sv
  have localize (a b : ℂ) :
      (∫ z in D, fderiv ℝ u z a * fderiv ℝ v z b) =
        ∫ z, fderiv ℝ g z a * fderiv ℝ v z b := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      by_cases h : z ∈ tsupport v
      · simp only [(eq z h).fderiv_eq (𝕜 := ℝ)]
      · simp [(zero_off h).2]
    · intro z hz
      simp [(zero_off (fun h => hz (sv h) : z ∉ tsupport v)).2]
  rw [localize, localize]
  exact Surface.Weyl.stokes c c' s cv d d' e e'

end Surface.Weyl
end
