/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.AnalyticExtremality

@[expose] public section
/-! # Normal-family compactness for Gardiner's marked sphere argument

Every uniformly bounded normalized coefficient sequence has a
subsequence whose maps and inverses converge to mutual homeomorphisms
on the compact sphere. This is the compactness portion of the extremal
attainment argument. Sharp distortion and relative isotopy of the
limiting homeomorphism are separate obligations. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology Metric Bornology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami
open Quasiconformal.AhlforsBers
variable {k : ℝ}

/-- Continuously extend every map in the planar motion closure to the
point at infinity. Uniform properness is essential for continuity of
this operation in the compact-open topology. -/
def motionSphere (kn : 0 ≤ k) (kl : k < 1) :
    motionClosure kl → C(Y,Y) :=
  fun g => ⟨extendAtInfinity g.val,extendAtInfinity_continuous _ g.val.continuous
    (motionClosure_proper kn kl g.property)⟩

theorem motionSphere_continuous (kn : 0 ≤ k) (kl : k < 1) :
    Continuous (motionSphere kn kl) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  rw [ContinuousAt,ContinuousMap.tendsto_nhds_compactOpen]
  intro S cs U op sub
  have ct : Tendsto (OnePoint.some : ℂ → Y) (cobounded ℂ) (𝓝 (∞:Y)) := by
    rw [Metric.cobounded_eq_cocompact,← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have bounded : ∃ N : ℝ, ∀ z : ℂ, (z:Y) ∈ S → N < ‖z‖ →
      ∀ v : motionClosure kl, motionSphere kn kl v (z:Y) ∈ U := by
    by_cases hi : (∞:Y) ∈ S
    · have nU : U ∈ 𝓝 (∞:Y) := op.mem_nhds (sub hi)
      obtain ⟨M,_,hM⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).mem_iff.mp (ct.eventually_mem nU)
      obtain ⟨N,_,hN⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).mem_iff.mp
        (motionClosure_eventually_large kn kl (M+1))
      refine ⟨N,fun z hz hn v => ?_⟩
      change (v.val z:Y) ∈ U
      apply hM
      have e := hN (show z ∉ closedBall (0:ℂ) N from fun hz' =>
        (not_le_of_gt hn) (mem_closedBall_zero_iff.mp hz')) _ v.property
      exact fun he => by
        have hh := mem_closedBall_zero_iff.mp he
        change M+1 ≤ ‖v.val z‖ at e
        linarith
    · have cS : ContinuousOn south S := south.continuousOn.mono (fun y hy => by
        rw [south_source]; exact fun eq => hi (mem_singleton_iff.mp eq ▸ hy))
      obtain ⟨N,bN⟩ := cs.exists_bound_of_continuousOn cS
      refine ⟨N,fun z hz hn v => ?_⟩
      have e := bN _ hz
      rw [south_coe] at e
      exact False.elim ((not_le_of_gt hn) e)
  obtain ⟨N,hN⟩ := bounded
  let T := (OnePoint.some : ℂ → Y) ⁻¹' S ∩ closedBall (0:ℂ) N
  have cT : IsCompact T := (isCompact_closedBall _ _).of_isClosed_subset
    ((cs.isClosed.preimage OnePoint.continuous_coe).inter isClosed_closedBall) inter_subset_right
  have su : MapsTo g.val T ((OnePoint.some : ℂ → Y) ⁻¹' U) := fun z hz => sub hz.1
  have lim : Tendsto (fun v : motionClosure kl => v.val) (𝓝 g) (𝓝 g.val) :=
    continuous_subtypeVal.continuousAt
  have ev := ContinuousMap.tendsto_nhds_compactOpen.mp lim T cT _
    (op.preimage OnePoint.continuous_coe) su
  filter_upwards [ev] with v hv z hz
  induction z using OnePoint.rec with
  | infty => exact sub hz
  | coe z =>
    by_cases h : ‖z‖ ≤ N
    · exact hv (show z ∈ T from ⟨hz,mem_closedBall_zero_iff.mpr h⟩)
    · exact hN z hz (lt_of_not_ge h) v

/-- A single compact subset of sphere maps contains the whole normalized
coefficient family of any radius strictly smaller than one. -/
theorem normalizedSolution_compact_envelope (kn : 0 ≤ k) (kl : k < 1) :
    ∃ K : Set C(Y,Y), IsCompact K ∧
      ∀ μ : Disk, ‖μ.val‖ ≤ k → (solution μ).val.toContinuousMap ∈ K := by
  let r := (1+k)/2
  have rp : 0 < r := by dsimp [r]; linarith
  have rl : r < 1 := by dsimp [r]; linarith
  have le : k ≤ r := by dsimp [r]; linarith
  let : CompactSpace (motionClosure rl) :=
    isCompact_iff_compactSpace.mp (motionClosure_compact rp.le rl)
  refine ⟨range (motionSphere rp.le rl),isCompact_range (motionSphere_continuous rp.le rl),?_⟩
  intro μ hμ
  refine ⟨⟨(planeSolution μ).toContinuousMap,planeSolution_mem_motionClosure μ rp rl (hμ.trans le)⟩,?_⟩
  ext z
  induction z using OnePoint.rec with
  | infty => exact (normalized μ).2.2.symm
  | coe z =>
    change (planeSolution μ z:Y) = (solution μ).val (z:Y)
    exact south.left_inv (finite_image (normalized μ).2.2 z)

/-- The inverses are also in one uniform coefficient ball. We need
only a uniform bound at this stage; the subsequent sharp-limit step
will have to preserve the optimal norm, not just this coarse bound. -/
theorem normalizedInverse_uniform_parameters (kn : 0 ≤ k) (kl : k < 1) :
    ∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ μ : Disk, ‖μ.val‖ ≤ k →
      ∃ ν : Disk, ‖ν.val‖ ≤ l ∧ (solution ν).val = (solution μ).val.symm := by
  let K := (1+k)/(1-k)
  have one : 1 ≤ K := (le_div_iff₀ (sub_pos.mpr kl)).mpr (by linarith)
  obtain ⟨l,ln,ll,H⟩ := uniform_parameters one
  refine ⟨l,ln,ll,fun μ hm => ?_⟩
  have q := (SphereQuadratic.RingQC.toFT (solution_dilatation μ).1).mono
    (show (1+‖μ.val‖)/(1-‖μ.val‖) ≤ K from by
      apply (div_le_div_iff₀ (sub_pos.mpr (mem_ball_zero_iff.mp μ.property)) (sub_pos.mpr kl)).mpr
      nlinarith)
  have p := (solution μ).property
  have inv := q.inverse (Homeomorph.refl Y) positiveId.oriented p.oriented
  have nm := normalized μ
  have normInv : Normalized (solution μ).val.symm :=
    ⟨(solution μ).val.symm_apply_eq.mpr nm.1.symm,
      (solution μ).val.symm_apply_eq.mpr nm.2.1.symm,
      (solution μ).val.symm_apply_eq.mpr nm.2.2.symm⟩
  obtain ⟨ν,hν,e⟩ := H _ normInv (SphereQuadratic.RingQC.ofFT inv (Positive.of_marking p).symm.marking)
  exact ⟨ν,hν,e.symm⟩

/-- Every norm-bounded sequence of normalized MRMT solutions admits a
subsequence of maps and inverse maps converging on the sphere to a
mutually inverse normalized pair. The proof does not use invariance
of domain or assume any a.e. convergence of the coefficients. -/
theorem normalizedSolution_subseq_homeomorph (kn : 0 ≤ k) (kl : k < 1)
    (a : ℕ → Disk) (ha : ∀ n, ‖(a n).val‖ ≤ k) :
    ∃ (g : Y ≃ₜ Y) (s : ℕ → ℕ), StrictMono s ∧ Normalized g ∧
      Tendsto (fun n => (solution (a (s n))).val.toContinuousMap) atTop (𝓝 g.toContinuousMap) ∧
      Tendsto (fun n => (solution (a (s n))).val.symm.toContinuousMap) atTop (𝓝 g.symm.toContinuousMap) := by
  obtain ⟨K,hK,H⟩ := normalizedSolution_compact_envelope kn kl
  obtain ⟨l,ln,ll,inv⟩ := normalizedInverse_uniform_parameters kn kl
  obtain ⟨L,hL,J⟩ := normalizedSolution_compact_envelope ln ll
  let b (n : ℕ) := ((solution (a n)).val.toContinuousMap,(solution (a n)).val.symm.toContinuousMap)
  have mem (n : ℕ) : b n ∈ K ×ˢ L := by
    refine ⟨H _ (ha n),?_⟩
    obtain ⟨ν,hν,e⟩ := inv _ (ha n)
    change (solution (a n)).val.symm.toContinuousMap ∈ L
    rw [← e]
    exact J _ hν
  obtain ⟨v,_,s,hs,lim⟩ := (hK.prod hL).isSeqCompact mem
  have lf (x : Y) : v.2 (v.1 x) = x := by
    have c : Continuous (fun v : C(Y,Y) × C(Y,Y) => v.2 (v.1 x)) :=
      continuous_snd.eval (continuous_fst.eval_const x)
    exact tendsto_nhds_unique (c.continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((solution (a (s n))).val.symm_apply_apply x).symm))
  have rt (x : Y) : v.1 (v.2 x) = x := by
    have c : Continuous (fun v : C(Y,Y) × C(Y,Y) => v.1 (v.2 x)) :=
      continuous_fst.eval (continuous_snd.eval_const x)
    exact tendsto_nhds_unique (c.continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((solution (a (s n))).val.apply_symm_apply x).symm))
  let g : Y ≃ₜ Y := ⟨⟨v.1,v.2,lf,rt⟩,v.1.continuous,v.2.continuous⟩
  have fix (x : Y) (hx : ∀ μ : Disk, (solution μ).val x = x) : g x = x := by
    exact tendsto_nhds_unique (((continuous_id (X := C(Y,Y))).eval_const x).continuousAt.tendsto.comp lim.fst_nhds)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx (a (s n))).symm))
  exact ⟨g,s,hs,⟨fix _ (fun μ => (normalized μ).1),fix _ (fun μ => (normalized μ).2.1),
    fix _ (fun μ => (normalized μ).2.2)⟩,lim.fst_nhds,lim.snd_nhds⟩

end Surface.Beltrami
end
