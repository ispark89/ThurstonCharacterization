/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatDistance

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}

private theorem cut_lip (b x y : ℝ) :
    dist (max 0 (b-x)) (max 0 (b-y)) ≤ |x-y| := by
  rw [Real.dist_eq,abs_le]
  have h := le_abs_self (x-y)
  have h' := neg_le_abs (x-y)
  constructor <;> simp only [max_def] <;> split_ifs <;> linarith

/-- The truncated distance to any center of an injective natural chart,
supported inside a compact subdisk, extends to a global test. -/
theorem disk_bump (pos : 0 < K) (op : IsOpen D) (nf : NaturalDevelopment q D f)
    (inj : InjOn f D) {u : ℂ} {r b : ℝ} (sub : Metric.closedBall u r ⊆ D)
    (_bp : 0 < b) (bl : b ≤ 1) (br : b * (‖stretch 1 K‖+1) ≤ r) :
    ∃ φ : FlatTest q K, ∀ v ∈ D, φ.val (f v) = max 0 (b-‖stretch 1 (1/K) (v-u)‖) := by
  let U := f '' D
  let T := f '' Metric.closedBall u r
  let S := stretch 1 (1/K)
  let g := Function.invFunOn f D
  let F := fun x => max 0 (b-‖S (g x - u)‖)
  have eq (z : ℂ) (hz : z ∈ D) : g (f z) = z := inj.leftInvOn_invFunOn hz
  have val (z : ℂ) (hz : z ∈ D) : F (f z) = max 0 (b-‖S (z-u)‖) := by simp [F,eq _ hz]
  have ct : ContinuousOn g U := by
    rintro _ ⟨v,hv,rfl⟩
    apply ContinuousAt.continuousWithinAt
    change Tendsto g (𝓝 (f v)) (𝓝 (g (f v)))
    rw [eq _ hv,← nf.map_nhds op hv,tendsto_map'_iff]
    apply tendsto_id.congr'
    filter_upwards [op.mem_nhds hv] with w hw
    exact (eq w hw).symm
  have cf : ContinuousOn F U := by unfold F; fun_prop
  have cl : IsClosed T :=
    ((isCompact_closedBall u r).image_of_continuousOn (nf.hol.continuousOn.mono sub)).isClosed
  have off (x : X) (m : x ∈ U) (n : x ∉ T) : F x = 0 := by
    obtain ⟨v,hv,rfl⟩ := m
    rw [val v hv,max_eq_left]
    apply sub_nonpos.mpr
    by_contra! lt
    apply n
    refine ⟨v,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (stretch_lower pos _).trans ((mul_le_mul_of_nonneg_right lt.le (by positivity)).trans br)
  have rng (x : X) (_ : x ∈ U) : F x ∈ Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (le_trans (sub_le_self _ (norm_nonneg _)) bl)⟩
  obtain ⟨φ,a,_⟩ := flat_bump (q := q) (K := K) (band_image_open op nf) cl
    (image_mono sub) off cf rng (by
      intro E k oe nk z hz m
      obtain ⟨v,hv,e⟩ := m
      obtain ⟨s,ss,sh⟩ := nk.match_germs nf oe op hz hv e.symm
      let τ := fun w : ℂ => v + s*(w-z)
      have td : Tendsto τ (𝓝 z) (𝓝 v) := by
        simpa [τ] using (show Continuous τ by unfold τ; fun_prop).continuousAt (x := z) |>.tendsto
      filter_upwards [sh,td (op.mem_nhds hv)] with w he hw
      change k w = f (τ w) at he
      rw [he,← e,val v hv,val _ hw]
      apply (cut_lip _ _ _).trans
      apply (abs_norm_sub_norm_le _ _).trans
      rw [norm_sub_rev,← map_sub,sub_sub_sub_cancel_right]
      change ‖S (v+s*(w-z)-v)‖ ≤ ‖S (w-z)‖
      rcases sq_eq_one_iff.mp ss with rfl|rfl <;> simp
      rw [norm_sub_rev])
  exact ⟨φ,fun v hv => (a (mem_image_of_mem f hv)).trans (val v hv)⟩

/-- Every regular natural chart contains a smaller disk on which the dual
distance equals the stretched Euclidean distance between any two points. -/
theorem flatDist_local (pos : 0 < K) (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {p : ℂ} (hp : p ∈ D) :
    ∃ ε > 0, Metric.ball p ε ⊆ D ∧ ∀ u ∈ Metric.ball p ε, ∀ v ∈ Metric.ball p ε,
      flatDist q K (f u) (f v) = ‖stretch 1 (1/K) (v-u)‖ := by
  obtain ⟨E,oe,pe,ed,inj⟩ := nf.locally_injective q op hp
  obtain ⟨a,ap,sub⟩ := Metric.isOpen_iff.mp oe p pe
  let r := a/2
  let b := min 1 (r / (‖stretch 1 K‖+1))
  have rp : 0 < r := half_pos ap
  have bp : 0 < b := lt_min zero_lt_one (by positivity)
  have br : b * (‖stretch 1 K‖+1) ≤ r :=
    (le_div_iff₀ (by positivity : 0 < ‖stretch 1 K‖+1)).mp (min_le_right _ _)
  let S := stretch 1 (1/K)
  have c : Continuous (fun t : ℂ × ℂ => ‖S (t.2-t.1)‖) := by fun_prop
  obtain ⟨d,dp,s⟩ := Metric.eventually_nhds_iff.mp
    (c.continuousAt (x := (p,p)) (gt_mem_nhds (by simpa using bp)))
  let ε := min r d
  have inc : Metric.ball p ε ⊆ E :=
    (Metric.ball_subset_ball ((min_le_left r d).trans (half_lt_self ap).le)).trans sub
  refine ⟨ε,lt_min rp dp,inc.trans ed,?_⟩
  intro u hu v hv
  have ur : dist u p < r := (lt_min_iff.mp (Metric.mem_ball.mp hu)).1
  have keep : Metric.closedBall u r ⊆ E := by
    intro w hw
    apply sub
    rw [Metric.mem_ball]
    have wu := Metric.mem_closedBall.mp hw
    unfold r at wu ur
    linarith [dist_triangle w u p]
  have sm : ‖S (v-u)‖ ≤ b := le_of_lt (s (y := (u,v)) (by
    rw [Prod.dist_eq]
    exact max_lt (lt_min_iff.mp (Metric.mem_ball.mp hu)).2 (lt_min_iff.mp (Metric.mem_ball.mp hv)).2))
  obtain ⟨φ,h⟩ := disk_bump pos oe (nf.mono ed) inj keep bp (min_le_left _ _) br
  refine le_antisymm (flatDist_chord K op nf _ _
    (((convex_ball p ε).segment_subset hu hv).trans (inc.trans ed))) ?_
  apply le_trans _ (test_le_flatDist φ _ _)
  rw [h u (inc hu),h v (inc hv),sub_self,map_zero,norm_zero,sub_zero,max_eq_right bp.le,
    max_eq_right (sub_nonneg.mpr sm),Real.dist_eq,sub_sub_cancel,abs_of_nonneg (norm_nonneg _)]

/-- The stronger regular-chart property required for local geodesic arguments. -/
def FlatModel.Exact (M : FlatModel q K) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f → ∀ p ∈ D,
    ∃ ε > 0, Metric.ball p ε ⊆ D ∧ ∀ u ∈ Metric.ball p ε, ∀ v ∈ Metric.ball p ε,
      dist (M.e (f u)) (M.e (f v)) = ‖stretch 1 (1/K) (v-u)‖

theorem flat_distance_exact [CompactSpace X] [ConnectedSpace X]
    (nz : ∃ x, x ∉ q.zeroLocus) (pos : 0 < K) :
    ∃ M : FlatModel q K, M.Exact := by
  refine ⟨canonicalModel nz pos,?_⟩
  intro D f op nf p hp
  exact flatDist_local pos op nf hp
end Teichmuller.Hubbard
