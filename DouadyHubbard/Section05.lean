/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Local
public import Foundations.HyperbolicSurfaces.ShortSpectrum

@[expose] public section
/-! # DH §5, pp. 275–276. Compactness is tested in *moduli*. -/
open Surface Thurston Set Function Filter Topology
noncomputable section
namespace DouadyHubbard
open Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S)

local instance : MetricSpace (TeichmullerSpace S F.P) := teichMetric F
local instance : TopologicalSpace (Moduli F) := moduliTopology F

section
open Intermediate Metric
variable {E X : Type*} [MetricSpace E] [TopologicalSpace X]
  {p : E → X}

/-- For an isometrically homogeneous cover, a ball sufficiently small
about one lift misses the entire other fiber. Its image downstairs
therefore separates the two points. -/
theorem separated_base (cov : IsCoveringMap p) (sur : Surjective p)
    (tr : TransitiveOver p) : T2Space X := by
  constructor
  intro a b ne
  obtain ⟨x,rfl⟩ := sur a
  obtain ⟨y,rfl⟩ := sur b
  obtain ⟨U,op,xU,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective x
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds xU)
  have sep : ∃ r : ℝ, 0 < r ∧ ∀ z, dist z x < r → p z ≠ p y := by
    by_cases h : ∃ z, dist z x < δ ∧ p z = p y
    · obtain ⟨w,hw,eq⟩ := h
      have neq : w ≠ x := by rintro rfl; exact ne eq
      refine ⟨dist w x,dist_pos.mpr neq,fun z hz e => ?_⟩
      have same := inj (small (mem_ball.mpr (hz.trans hw)))
        (small (mem_ball.mpr hw)) (e.trans eq.symm)
      exact ne_of_lt hz (by rw [same])
    · exact ⟨δ,pos,fun z hz e => h ⟨z,hz,e⟩⟩
  obtain ⟨r,rp,away⟩ := sep
  refine ⟨p '' ball x (r/2),p '' ball y (r/2),
    cov.isOpenMap _ isOpen_ball,cov.isOpenMap _ isOpen_ball,
    mem_image_of_mem p (mem_ball_self (half_pos rp)),
    mem_image_of_mem p (mem_ball_self (half_pos rp)),disjoint_left.mpr ?_⟩
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  obtain ⟨g,pg,eq⟩ := tr _ _ e
  apply away (g y) _ (pg y)
  have a := dist_triangle (g y) (g v) x
  rw [g.dist_eq,dist_comm y v,eq] at a
  linarith [mem_ball.mp hu,mem_ball.mp hv]

/-- A Cauchy sequence with relatively compact projection converges.
Take a lift of a cluster point downstairs and translate a whole tail
into one injectivity ball at that lift. -/
theorem cauchy_of_compact_projection (cov : IsCoveringMap p) (sur : Surjective p)
    (tr : TransitiveOver p) {u : ℕ → E} (hu : CauchySeq u)
    {K : Set X} (hc : IsCompact K) (inK : ∀ n, p (u n) ∈ K) :
    ∃ z, Tendsto u atTop (𝓝 z) := by
  have core : map (p ∘ u) atTop ≤ 𝓟 K :=
    le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall inK))
  obtain ⟨y,_,hy⟩ := hc core
  obtain ⟨x,rfl⟩ := sur y
  obtain ⟨U,op,xU,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective x
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds xU)
  have often (r : ℝ) (hr : 0 < r) :
      ∃ᶠ n in atTop, p (u n) ∈ p '' ball x r := by
    exact frequently_map.mp ((clusterPt_iff_frequently.mp hy) _
      ((cov.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem p (mem_ball_self hr))))
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (δ/2) (half_pos pos)
  obtain ⟨i,⟨w,hw,eq⟩,hi⟩ :=
    ((often _ (half_pos pos)).and_eventually (eventually_ge_atTop N)).exists
  obtain ⟨g,pg,gi⟩ := tr _ _ eq.symm
  have tail (n : ℕ) (hn : N ≤ n) : g (u n) ∈ U := by
    apply small
    rw [mem_ball]
    have est := dist_triangle (g (u n)) (g (u i)) x
    rw [g.dist_eq,gi] at est
    linarith [mem_ball.mp hw,hN n hn i hi]
  refine ⟨g.symm x,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos he)
  obtain ⟨j,⟨z,hz,ez⟩,hj⟩ :=
    ((often _ (lt_min pos (half_pos he))).and_eventually
      (eventually_ge_atTop (max N M))).exists
  obtain ⟨jn,jm⟩ := max_le_iff.mp hj
  obtain ⟨hzd,hze⟩ := lt_min_iff.mp (mem_ball.mp hz)
  have same := inj (tail _ jn) (small (mem_ball.mpr hzd)) ((pg _).trans ez.symm)
  filter_upwards [eventually_ge_atTop M] with n hn
  have est := dist_triangle (u n) (u j) (g.symm x)
  have left : dist (u j) (g.symm x) = dist z x := by
    rw [← g.dist_eq,same,g.apply_symm_apply]
  linarith [hM n hn j jm]
end

omit [CompactSpace S] in
/-- Separatedness follows from the isometric action over the marking quotient. -/
theorem External.moduli_hausdorff : T2Space (Moduli F) :=
  separated_base (External.pure_cover F).2.1 (projection_onto F) (projection_trans F)

def CompactProjection (x : TeichmullerSpace S F.P) : Prop :=
  IsCompact (closure (range fun n : ℕ => proj F (F.sigma^[n] x)))

section
open Intermediate Metric
variable {E X : Type*} [MetricSpace E] [TopologicalSpace X]

/-- A compact set in the base admits a common radius and contraction
factor for all lifts. The intermediate cover removes the choice of branch. -/
theorem uniform_local_rate [PreconnectedSpace E] {p : E → X}
    (cov : IsCoveringMap p) (onto : Surjective p) (tr : TransitiveOver p)
    (u : E → E) (fin : FiniteBranches p u) (rate : LocalRate u) {K : Set X}
    (hc : IsCompact K) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ a b, p a ∈ K →
      dist a b < 1-k → dist (u a) (u b) ≤ k * dist a b := by
  have compact := compact_cover_preimage (both_covers cov onto tr u).2 fin hc
  let P := fun (z : Quotient (relation p u)) (k : ℝ) =>
    ∀ a, up p u a = z → ∀ b, dist a b < 1-k → dist (u a) (u b) ≤ k * dist a b
  have mono (z) (r s : ℝ) (le : r ≤ s) (hr : P z r) : P z s :=
    fun a eq b hb => (hr _ eq _ (by linarith)).trans
      (mul_le_mul_of_nonneg_right le dist_nonneg)
  have loc (z) (hz : z ∈ down p u ⁻¹' K) :
      ∃ k, 0 < k ∧ k < 1 ∧ ∀ᶠ w in 𝓝 z, P w k := by
    have qt : IsQuotientMap (up p u) := isQuotientMap_quotient_mk'
    obtain ⟨x,rfl⟩ := qt.surjective z
    obtain ⟨r,rp,r1,δ,pos,H⟩ := rate x
    let k := max r (1-δ/2)
    have kr : r ≤ k := le_max_left _ _
    have kd : 1-δ/2 ≤ k := le_max_right _ _
    refine ⟨k,rp.trans_le kr,max_lt r1 (by linarith),?_⟩
    have op : IsOpenMap (up p u) := up_open
    filter_upwards [op.image_mem_nhds (ball_mem_nhds x (half_pos pos))]
    rintro _ ⟨a,ha,rfl⟩ b e c hc
    obtain ⟨g,f,_,_,eq,rfl⟩ : Related p u a b := Quotient.exact e.symm
    obtain ⟨d,rfl⟩ := g.surjective c
    rw [g.dist_eq] at hc
    rw [eq,eq,f.dist_eq,g.dist_eq]
    have ad := mem_ball.mp ha
    have dx := dist_triangle d a x
    rw [dist_comm d a] at dx
    exact (H a d (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right kr dist_nonneg)
  obtain ⟨k,kp,k1,uniform⟩ := compact_factor compact P mono loc
  exact ⟨k,kp,k1,fun a b ha hb => uniform (up p u a) ha a rfl b hb⟩

/-- On a preconnected metric space, nonexpansion propagates an attracting
neighborhood of a reference orbit to the entire space. The first entry time
into that neighborhood may depend on the second point. -/
theorem geometric_basin [PreconnectedSpace E] (f : E → E) (lip : LipschitzWith 1 f)
    (x : E) {k : ℝ} (kp : 0 < k) (k1 : k < 1)
    (step : ∀ n : ℕ, ∀ b : E, dist (f^[n] x) b < 1-k →
      dist (f (f (f^[n] x))) (f (f b)) ≤ k * dist (f^[n] x) b)
    (y : E) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ C * r ^ n := by
  let r := Real.sqrt k
  have rp : 0 < r := Real.sqrt_pos.mpr kp
  have sq : r^2 = k := Real.sq_sqrt kp.le
  have r1 : r < 1 := by nlinarith
  have nonexp (a b : E) (n : ℕ) : dist (f^[n] a) (f^[n] b) ≤ dist a b := by
    simpa using (lip.iterate n).dist_le_mul a b
  let B : Set E := {z | ∃ N : ℕ, dist (f^[N] x) (f^[N] z) < 1-k}
  have bound (z : E) (hz : z ∈ B) :
      ∃ C : ℝ, ∀ n : ℕ, dist (f^[n] x) (f^[n] z) ≤ C * r^n := by
    obtain ⟨N,hN⟩ := hz
    let C := dist x z / r^(N+1)
    have early (n : ℕ) (hn : n ≤ N+1) : dist (f^[n] x) (f^[n] z) ≤ C * r^n := by
      apply (nonexp x z n).trans
      unfold C
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le r1.le hn) dist_nonneg
    refine ⟨C,fun n => ?_⟩
    induction n using Nat.twoStepInduction with
    | zero => exact early 0 (by omega)
    | one => exact early 1 (by omega)
    | more n ih _ =>
      by_cases hn : n < N
      · exact early _ (by omega)
      have en := nonexp (f^[N] x) (f^[N] z) (n-N)
      rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega)] at en
      have h := step n (f^[n] z) (en.trans_lt hN)
      rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',iterate_succ_apply']
      exact h.trans ((mul_le_mul_of_nonneg_left ih kp.le).trans_eq (by rw [pow_add,sq];ring))
  have small (a b : E) (hab : dist a b < (1-k)/2) (ha : a ∈ B) : b ∈ B := by
    obtain ⟨C,hC⟩ := bound a ha
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).const_mul C
    rw [mul_zero] at t
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (show 0 < (1-k)/2 by linarith))).exists
    refine ⟨n,?_⟩
    exact (dist_triangle _ (f^[n] a) _).trans_lt
      ((add_lt_add ((hC n).trans_lt hn) ((nonexp a b n).trans_lt hab)).trans_eq (by ring))
  have prop : x ∈ B ↔ y ∈ B := by
    refine isPreconnected_univ.induction₂ (fun a b => a ∈ B ↔ b ∈ B) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ x) (mem_univ y)
    intro a _
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ball_mem_nhds a (show 0 < (1-k)/2 by linarith)] with b hb
    have ba := mem_ball.mp hb
    exact ⟨small a b (by rwa [dist_comm]),small b a ba⟩
  obtain ⟨C,hC⟩ := bound y (prop.mp ⟨0, by simpa using sub_pos.mpr k1⟩)
  exact ⟨r,C,rp,r1,hC⟩

end


/-- Compactness of the projected orbit gives a uniform contraction
radius along it. Propagation uses connectedness, not existence of
geodesic segments in the Teichmüller metric. -/
theorem geometric_pair (hyp : F.HyperbolicOrbifold)
    (x : TeichmullerSpace S F.P) (h : CompactProjection F x)
    (y : TeichmullerSpace S F.P) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℕ,
      dist (F.sigma^[n] x) (F.sigma^[n] y) ≤ C * r ^ n := by
  obtain ⟨connected,cov,_⟩ := External.pure_cover F
  obtain ⟨G,_,hp,graph⟩ := composite_graph F
  obtain ⟨k,kp,k1,bound⟩ := uniform_local_rate cov (projection_onto F) (projection_trans F)
    _ (finite_branches F G hp _ graph) (second_rate F hyp) h
  refine geometric_basin _ (sigma_nonexpanding F) x kp k1 ?_ y
  intro n b hb
  exact bound _ _ (subset_closure ⟨n,rfl⟩) hb

/-- Proposition 5.1. All points approach a compactly projected reference
orbit, so any limit point of the full sequence is the unique fixed point. -/
theorem proposition_5_1 (hyp : F.HyperbolicOrbifold) (x : TeichmullerSpace S F.P) :
    ((∃ y, Tendsto (fun n : ℕ => F.sigma^[n] x) atTop (𝓝 y)) ↔ CompactProjection F x) ∧
    ∀ y, Tendsto (fun n : ℕ => F.sigma^[n] x) atTop (𝓝 y) →
      IsFixedPt F.sigma y ∧ ∀ z, IsFixedPt F.sigma z → z = y := by
  let := External.moduli_hausdorff F
  have project (y : TeichmullerSpace S F.P)
      (hy : Tendsto (fun n : ℕ => F.sigma^[n] x) atTop (𝓝 y)) : CompactProjection F x := by
    have c : Continuous (proj F) := continuous_coinduced_rng
    have t : Tendsto (fun n : ℕ => proj F (F.sigma^[n] x)) atTop (𝓝 (proj F y)) :=
      (c.tendsto y).comp hy
    exact t.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  refine ⟨⟨fun ⟨y,h⟩ => project y h, ?_⟩, ?_⟩
  · intro h
    obtain ⟨r,C,_,hr,bound⟩ := geometric_pair F hyp x h (F.sigma x)
    have step : ∀ n : ℕ, dist (F.sigma^[n] x) (F.sigma^[n+1] x) ≤ C * r ^ n := by
      simpa only [iterate_succ_apply] using bound
    exact cauchy_of_compact_projection (External.pure_cover F).2.1
      (projection_onto F) (projection_trans F)
      (cauchySeq_of_le_geometric (f := fun n => F.sigma^[n] x) r C hr step)
      h (fun n => subset_closure ⟨n,rfl⟩)
  · intro y hy
    have h₁ : Tendsto (fun n : ℕ => F.sigma (F.sigma^[n] x)) atTop (𝓝 y) := by
      simpa only [Function.comp_def, iterate_succ_apply'] using hy.comp (tendsto_add_atTop_nat 1)
    refine ⟨tendsto_nhds_unique (((sigma_nonexpanding F).continuous.tendsto y).comp hy) h₁, ?_⟩
    intro z hz
    obtain ⟨r,C,rp,r1,h⟩ := geometric_pair F hyp x (project y hy) z
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).const_mul C
    rw [mul_zero] at t
    have close : Tendsto (fun n : ℕ => dist (F.sigma^[n] x) z) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
        (fun _ => dist_nonneg) (fun n => ?_)
      simpa only [(hz.iterate n).eq] using h n
    exact (dist_eq_zero.mp (tendsto_nhds_unique (hy.dist tendsto_const_nhds) close)).symm

end DouadyHubbard
