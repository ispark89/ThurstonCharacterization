/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.LogBarrier
public import Foundations.SurfaceTopology.Epstein.EpsteinExhaust
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] (H : X ≃ₜ ℂ) {R : ℝ}

def planeDisk (R : ℝ) : Opens X := ⟨H ⁻¹' ball 0 R,isOpen_ball.preimage H.continuous⟩

def diskInc (R : ℝ) (x : planeDisk H R) : closedBall (0:ℂ) R :=
  ⟨H x.val,ball_subset_closedBall x.property⟩

lemma inc_range : range (diskInc H R) = Subtype.val ⁻¹' ball 0 R := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact x.property
  intro h
  refine ⟨⟨H.symm y.val,show H (H.symm y.val) ∈ ball 0 R by rwa [H.apply_symm_apply]⟩,?_⟩
  exact Subtype.ext (H.apply_symm_apply _)

lemma disk_border (r : 0 < R) : Border (diskInc H R) := by
  have c : Continuous (diskInc H R) :=
    (H.continuous.comp continuous_subtypeVal).subtype_mk _
  constructor
  · refine ⟨?_,by rw [inc_range]; exact isOpen_ball.preimage continuous_subtypeVal⟩
    exact IsEmbedding.of_comp c continuous_subtypeVal (H.isEmbedding.comp IsEmbedding.subtypeVal)
  · intro y
    rw [inc_range,IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact ball_subset_closedBall),
      closure_ball _ r.ne']
    exact y.property
  · rw [inc_range]
    refine ⟨⟨R,by simp [abs_of_pos r]⟩,?_⟩
    change ¬(R:ℂ) ∈ ball 0 R
    simp [abs_of_pos r]

lemma disk_sc (r : 0 < R) : SimplyConnectedSpace (planeDisk H R) := by
  change IsSimplyConnected (H ⁻¹' ball 0 R)
  rw [←H.isSimplyConnected_image,image_preimage_eq _ H.surjective]
  let := (convex_ball (0:ℂ) R).contractibleSpace ⟨0,mem_ball_self r⟩
  unfold IsSimplyConnected
  infer_instance

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
lemma disk_exterior (r : 0 < R) : ExteriorCharts (diskInc H R) := by
  let Y := ↥(closedBall (0:ℂ) R)
  intro y hy
  have h : ‖y.val‖ = R := by
    rw [inc_range,mem_preimage,mem_ball,dist_zero_right] at hy
    exact le_antisymm (by simpa only [mem_closedBall,dist_zero_right] using y.property) (not_lt.mp hy)
  let e := chartAt ℂ (H.symm y.val)
  let g := fun w => e (H.symm w) - e (H.symm y.val)
  have m : H.symm y.val ∈ e.source := mem_chart_source _ _
  have cg : ContinuousAt g y.val :=
    ((e.continuousAt m).comp H.symm.continuous.continuousAt).sub continuousAt_const
  have gz : g y.val = 0 := sub_self _
  obtain ⟨d,hd,s⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (H.symm.continuous.continuousAt (e.open_source.mem_nhds m))
    (cg.norm (gt_mem_nhds (show ‖g y.val‖ < 1 by simp [gz]))))
  have gi : InjOn g (ball y.val d) :=
    fun _ a _ b q => H.symm.injective (e.injOn (s a).1 (s b).1 (sub_left_inj.mp q))
  have gc : ContinuousOn g (ball y.val d) :=
    (e.continuousOn.comp H.symm.continuous.continuousOn (fun _ a => (s a).1)).sub continuousOn_const
  obtain ⟨L,cl,eq⟩ := lens_log r hd h gc (fun _ a q => gi a (mem_ball_self hd) (q.trans gz.symm))
  let V : Set Y := Subtype.val ⁻¹' ball y.val (d/2)
  have o : IsOpen V := isOpen_ball.preimage continuous_subtypeVal
  have my : y ∈ V := mem_ball_self (half_pos hd)
  have sv : MapsTo Subtype.val (closure V) (ball y.val d) := by
    intro t ht
    have u := continuous_subtypeVal.closure_preimage_subset (ball y.val (d/2)) ht
    rw [closure_ball _ (half_pos hd).ne'] at u
    exact closedBall_subset_ball (half_lt_self hd) u
  have sl : MapsTo Subtype.val (closure V \ {y}) (ball y.val d ∩ ball (-y.val) (2*R)) :=
    fun t ht => ⟨sv ht.1,tangent_lens r h t.property (fun a => ht.2 (Subtype.ext a))⟩
  let G : Y → ℂ := g ∘ Subtype.val
  let F : Y → ℂ := L ∘ Subtype.val
  have cf : ContinuousOn F (closure V \ {y}) := cl.comp continuous_subtypeVal.continuousOn sl
  have ef : EqOn (cexp ∘ F) G (closure V \ {y}) := fun _ ht => eq (sl ht)
  have sm : ∀ t ∈ closure V, ‖G t‖ < 1 := fun _ ht => (s (sv ht)).2
  refine ⟨V,fun t => @ite ℂ (t = y) (Classical.propDecidable _) 1 (logPeak (F t)),0,o,my,
    peak_cont ((gc.comp continuous_subtypeVal.continuousOn sv) y (subset_closure my)) gz cf ef sm,
    by simp,?_,?_⟩
  · intro t ht n
    simp only [ite_true,ite_eq_right n,dist_zero_right,norm_one]
    apply logPeak_gt
    rw [show cexp (F t) = G t from ef (show t ∈ closure V \ {y} from ⟨ht,n⟩)]
    exact sm t ht
  intro j hj z hz
  have b := (disk_border H r).emb
  have ci := b.continuous.comp_continuousOn j.continuousOn_symm
  apply peak_analytic cf ef sm (fun _ a _ u q => Subtype.ext (gi (sv a) (sv u) q))
    (ci.isOpen_inter_preimage j.open_target o) (ci.mono inter_subset_left)
    (fun _ a _ u q => j.symm.injOn a.1 u.1 (b.injective q)) _ hz
  · have ne : Nonempty (planeDisk H R) := ⟨j.symm z⟩
    obtain ⟨x,rfl⟩ := Opens.chart_eq ne hj
    let l := chartAt ℂ x.val
    have v := l.subtypeRestr_target_subset ne hz.1
    have w (t) (ht : t ∈ (l.subtypeRestr ne).target) :
        H.symm (diskInc H R ((l.subtypeRestr ne).symm t)).val = l.symm t :=
      (H.symm_apply_apply _).trans (l.subtypeRestr_symm_eqOn ne ht).symm
    have a : l.symm z ∈ e.source := by
      rw [←w z hz.1]
      exact (s (sv (subset_closure hz.2))).1
    apply ((change_analytic (chart_mem_atlas ℂ (H.symm y.val)) (chart_mem_atlas ℂ x.val) v a).sub
      (show AnalyticAt ℂ (fun _ => e (H.symm y.val)) z from analyticAt_const)).congr
    filter_upwards [(l.subtypeRestr ne).open_target.mem_nhds hz.1] with t ht
    exact congrArg (fun u => e u - e (H.symm y.val)) (w t ht).symm
  · exact fun t ht => ⟨subset_closure ht.2,fun q => hy ⟨j.symm t,q⟩⟩

theorem noncompact_exhaustion {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] [SimplyConnectedSpace M]
    [SecondCountableTopology M] [NoncompactSpace M] (p : M) :
    Nonempty (DiskExhaustion M p) := by
  let : ChartedSpace Surface.Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  let : ChartedSpace Surface.Plane M := ChartedSpace.comp Surface.Plane ℂ M
  obtain ⟨A⟩ := Surface.Epstein.noncompact_plane M
  let ρ := fun n : ℕ => ‖A p‖ + n + 1
  have r (n) : 0 < ρ n := by unfold ρ; positivity
  let U := fun n => planeDisk A (ρ n)
  let sc : ∀ n, SimplyConnectedSpace (U n) := fun n => disk_sc A (r n)
  let lc : ∀ n, LocallyPathConnectedSpace (U n) := fun n => ChartedSpace.locallyPathConnectedSpace ℂ (U n)
  refine DiskExhaustion.of_bordered_domains U ?_ ?_ ?_ (Y := fun n => ↥(closedBall (0:ℂ) (ρ n)))
    (fun n => diskInc A (ρ n)) (fun n => disk_border A (r n)) (fun n => disk_exterior A (r n))
  · intro i j hij x hx
    exact ball_subset_ball (show ρ i ≤ ρ j by unfold ρ; gcongr) (show A x ∈ ball 0 (ρ i) from hx)
  · change A p ∈ ball 0 (ρ 0)
    simp [ρ]
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt ‖A x‖
  refine ⟨n,show A x ∈ ball 0 (ρ n) from ?_⟩
  rw [mem_ball,dist_zero_right]
  unfold ρ
  linarith [norm_nonneg (A p)]

namespace DiskExhaustion
omit [IsManifold 𝓘(ℂ) ω X]

variable {p : X} (a : DiskExhaustion X p) {e : OpenPartialHomeomorph X ℂ}

/-- At the pole record the derivative in place of the vanishing map value. -/
def magnitude (e : OpenPartialHomeomorph X ℂ) (n : ℕ) (x : X) : ℝ :=
  if x = p then ‖deriv ((a.maps n).F ∘ e.symm) 0‖ else ‖(a.maps n).F x‖

lemma magnitude_eventually (he : e ∈ atlas ℂ X) (m : (0:ℂ) ∈ e.target)
    (z : e.symm 0 = p) (x : X) :
    ∀ᶠ n in atTop, Real.exp (-(a.green e n x)) = a.magnitude e n x := by
  obtain ⟨N,b⟩ := a.covers x
  filter_upwards [eventually_ge_atTop N] with n hn
  have u := a.mono hn b
  by_cases q : x = p
  · simp only [green,DiskMap.potential,magnitude,ite_eq_left q,neg_neg]
    exact Real.exp_log (norm_pos_iff.mpr ((a.maps n).deriv_ne he m z))
  simp only [green,DiskMap.potential,magnitude,ite_eq_right q,ite_eq_left u,neg_neg]
  apply Real.exp_log
  exact norm_pos_iff.mpr ((a.maps n).nz u q)

theorem magnitude_alternative [T2Space X] [PreconnectedSpace X]
    (he : e ∈ atlas ℂ X) (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p) :
    (∃ G : X → ℝ, HarmonicOff G p ∧ (∀ x ≠ p, 0 < G x) ∧
      (∀ x, Tendsto (fun n => a.magnitude e n x) atTop (𝓝 (Real.exp (-G x)))) ∧
      ∃ R : ℝ, 0 < R ∧ ball 0 R ⊆ e.target ∧
        HarmonicOnNhd ((G ∘ e.symm) + pole 0) (ball 0 R)) ∨
    ∀ x, Tendsto (fun n => a.magnitude e n x) atTop (𝓝 0) := by
  rcases a.alternative he m z with ⟨G,h,b,l,t⟩|l
  · exact Or.inl ⟨G,h,b,fun x => (l x).neg.rexp.congr' (a.magnitude_eventually he m z x),t⟩
  exact Or.inr fun x => (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (l x))).congr'
    (a.magnitude_eventually he m z x)

end DiskExhaustion
end Uniformization.Perron
