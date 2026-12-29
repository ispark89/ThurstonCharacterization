/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Matching
public import Foundations.RiemannSurfaces.Perron.Green
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

def ringK := closedBall (0 : ℂ) 2 \ ball 0 1
def ringD := ball (0 : ℂ) 2 \ closedBall 0 1

lemma ringSub : ringD ⊆ ringK := sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall

lemma norm_mem {z : ℂ} (h : z ∈ ringK) : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  simpa [ringK,mem_ball,mem_closedBall,and_comm] using h

lemma ringOne : sphere (0 : ℂ) 1 ⊆ ringK := by
  intro z hz
  simp only [mem_sphere,dist_zero_right] at hz
  simp [ringK,hz]

lemma ringTwo : sphere (0 : ℂ) 2 ⊆ ringK := by
  intro z hz
  simp only [mem_sphere,dist_zero_right] at hz
  simp [ringK,hz]

def innerGreen (f : Trace) (z : ℂ) := liftTrace f z + Real.log 2 - pole 0 z

lemma inner_harmonic (f : Trace) :
    HarmonicOnNhd (innerGreen f) (ball 0 2 \ {(0:ℂ)}) := by
  have d := (lift_sol f).harmonicOnNhd
  exact ((d.mono sdiff_subset).add (fun _ _ => harmonicAt_const (Real.log 2))).sub
    (pole_harmonic (by simp))

lemma inner_cont (f : Trace) : ContinuousOn (innerGreen f) ringK := by
  have a := (lift_sol f).continuousOn
  rw [closure_ball 0 (by norm_num : (2:ℝ) ≠ 0)] at a
  have b : (0:ℂ) ∉ ringK := by simp [ringK]
  exact ((a.mono sdiff_subset).add continuousOn_const).sub (pole_harmonic b).continuousOn

lemma inner_blowup (f : Trace) : Tendsto (innerGreen f) (𝓝[≠] 0) atTop := by
  have d := (lift_sol f).harmonicOnNhd.continuousOn.continuousAt
    (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 2))
  have t := d.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
  have b := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE (0 : ℂ))
  apply Filter.tendsto_atTop.2
  intro m
  filter_upwards [b.eventually (eventually_le_atBot (liftTrace f 0 + Real.log 2 - 1 - m)),
    t.eventually (lt_mem_nhds (by linarith : liftTrace f 0 - 1 < liftTrace f 0))] with z h a
  change pole 0 z ≤ _ at h
  unfold innerGreen
  linarith

lemma ring_unique {F G : ℂ → ℝ} (c : ContinuousOn F ringK) (d : HarmonicOnNhd F ringD)
    (e : ContinuousOn G ringK) (j : HarmonicOnNhd G ringD)
    (l : EqOn F G (sphere 0 1)) (r : EqOn F G (sphere 0 2)) : EqOn F G ringK := by
  have o : IsOpen ringD := isOpen_ball.sdiff isClosed_closedBall
  have k : IsCompact ringK := (isCompact_closedBall _ _).diff isOpen_ball
  have bd (z) (h : z ∈ ringK \ ringD) : F z = G z := by
    rcases (norm_mem h.1).1.eq_or_lt with a|a
    · exact l (by simpa [mem_sphere] using a.symm)
    rcases (norm_mem h.1).2.eq_or_lt with b|b
    · exact r (by simpa [mem_sphere] using b)
    exact (h.2 (by simp [ringD,a,b])).elim
  intro z hz
  exact le_antisymm
    (maximum k o ringSub c (local_of_harmonic o d) e j (fun w h => (bd w h).le) hz)
    (maximum k o ringSub e (local_of_harmonic o j) c d (fun w h => (bd w h).ge) hz)

lemma harmonic_pull {D : Set ℂ} {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (o : IsOpen D) (d : HarmonicOnNhd f D) (a : AnalyticAt ℂ g z) (m : g z ∈ D) :
    HarmonicAt (f ∘ g) z := by
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o _ m
  obtain ⟨F,h,e⟩ := (d.mono s).exists_analyticOnNhd_ball_re_eq
  have b := (h (g z) (mem_ball_self p)).comp a
  apply (harmonicAt_congr_nhds _).mp b.harmonicAt_re
  filter_upwards [a.continuousAt (ball_mem_nhds _ p)] with t ht
  exact e ht

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [CompactSpace Y] [ConnectedSpace X]
  [IsManifold 𝓘(ℂ) ω X] {i : X → Y} {B : Set Y}

/-- Exterior after cutting out the open unit coordinate disk. A is the new circle,
B the original boundary. The annular inverse chart runs from radius one to two. -/
structure Cut (i : X → Y) (B : Set Y) where
  A : Set Y
  boundary : (range i)ᶜ = B ∪ A
  cb : IsClosed B
  ca : IsClosed A
  dis : Disjoint B A
  ne : B.Nonempty
  φ : Y → ℂ
  cφ : ContinuousOn φ A
  one : MapsTo φ A (sphere 0 1)
  γ : ℂ → Y
  cg : ContinuousOn γ ringK
  atOne : MapsTo γ (sphere 0 1) A
  inverse : ∀ z ∈ sphere (0:ℂ) 1, φ (γ z) = z
  atTwo : MapsTo γ (sphere 0 2) (range i)
  j : OpenPartialHomeomorph X ℂ
  hj : j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  incl : ringD ⊆ j.target
  chart : EqOn γ (i ∘ j.symm) ringD

omit [T2Space X] [ConnectedSpace X] in
lemma harmonic_maximal {f : X → ℝ} (h : Harmonic f) {j : OpenPartialHomeomorph X ℂ}
    (hj : j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) : HarmonicOnNhd (f ∘ j.symm) j.target := by
  intro z hz
  let l := chartAt ℂ (j.symm z)
  have m : j.symm z ∈ l.source := mem_chart_source ℂ _
  have hl : l ∈ atlas ℂ X := chart_mem_atlas ℂ _
  have b := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) hl
  have d : ContDiffOn ℂ ω (l ∘ j.symm) (j.symm.trans l).source :=
    fun w hw => ((IsManifold.compatible_of_mem_maximalAtlas hj b).1 w ⟨hw,w,rfl⟩).mono
      (fun v hv => ⟨hv,v,rfl⟩)
  have a := (d.contDiffAt ((j.symm.trans l).open_source.mem_nhds ⟨hz,m⟩)).analyticAt
  apply (harmonicAt_congr_nhds _).mpr (harmonic_pull l.open_target (h l hl) a (l.map_source m))
  filter_upwards [(j.symm.continuousAt hz) (l.open_source.mem_nhds m)] with w hw
  exact (congrArg f (l.left_inv hw)).symm

omit [T2Space X] [T2Space Y] [CompactSpace Y] [ConnectedSpace X] in
lemma Cut.agree (C : Cut i B) {U : Y → ℝ} {f : Trace}
    (c : Continuous U) (d : Harmonic (U ∘ i))
    (e : EqOn U (transfer B C.φ f) (range i)ᶜ)
    (q : ∀ t ∈ sphere (0 : ℂ) 2, U (C.γ t) = data f t) :
    EqOn (U ∘ C.γ) (innerGreen f) ringK := by
  refine ring_unique (c.comp_continuousOn C.cg) ?_ (inner_cont f) ?_ ?_ ?_
  · intro z hz
    apply (harmonicAt_congr_nhds _).mpr (harmonic_maximal d C.hj z (C.incl hz))
    have op : IsOpen ringD := isOpen_ball.sdiff isClosed_closedBall
    filter_upwards [op.mem_nhds hz] with t ht
    exact congrArg U (C.chart ht)
  · apply (inner_harmonic f).mono
    rintro z ⟨m,n⟩
    exact ⟨m,by rintro rfl; exact n (mem_closedBall_self (by norm_num))⟩
  · intro z hz
    have a := C.atOne hz
    have n : C.γ z ∉ B := fun h => C.dis.le_bot ⟨h,a⟩
    have r : C.γ z ∈ (range i)ᶜ := by rw [C.boundary];exact Or.inr a
    have t : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    simp [e r,transfer,n,C.inverse z hz,innerGreen,pole,t]
  · intro z hz
    have t : ‖z‖ = 2 := by simpa [mem_sphere] using hz
    have n : z ∉ ball (0:ℂ) 2 := by simp [t]
    simp only [Function.comp_apply,q z hz,innerGreen,liftTrace,disk_out n,pole,sub_zero,t]
    ring

lemma trace_lower (f : Trace) {M : ℝ} (b : ∀ z ∈ sphere (0:ℂ) 2, M ≤ data f z)
    (z : ℂ) (hz : z ∈ closedBall 0 2) : M ≤ liftTrace f z := by
  have d : HarmonicOnNhd (fun _ : ℂ => M) (closedBall 0 2) := fun _ _ => harmonicAt_const _
  have a := disk_order (by norm_num : (0:ℝ) < 2) continuousOn_const (data_cont f) b hz
  rwa [disk_fix d] at a

omit [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ) ω X] in
lemma Cut.positive (C : Cut i B) (h : Border i) {U : Y → ℝ} {f : Trace}
    (c : Continuous U) (d : Harmonic (U ∘ i))
    (e : EqOn U (transfer B C.φ f) (range i)ᶜ)
    (q : ∀ t ∈ sphere (0 : ℂ) 2, U (C.γ t) = data f t) :
    (∀ y ∉ B, 0 < U y) ∧ (∀ z ∈ ball (0:ℂ) 2 \ {0}, 0 < innerGreen f z) := by
  obtain ⟨w,bw⟩ := C.ne
  obtain ⟨t,_,m⟩ := isCompact_univ.exists_isMinOn ⟨w,mem_univ _⟩ c.continuousOn
  have l (z) (hz : z ∈ sphere (0:ℂ) 2) : U t ≤ data f z := by
    rw [← q z hz]
    exact m (mem_univ _)
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gt (y) (a : y ∈ C.A) : U t < U y := by
    have n : y ∉ B := fun b => C.dis.le_bot ⟨b,a⟩
    rw [e (show y ∈ (range i)ᶜ by rw [C.boundary];exact Or.inr a),transfer,ite_eq_right n]
    exact (trace_lower f l _ (ringOne (C.one a)).1).trans_lt (lt_add_of_pos_right _ lp)
  have strict (x : X) : U t < U (i x) := by
    apply lt_of_le_of_ne (m (mem_univ _))
    intro eq
    have neg : Harmonic (fun x => -U (i x)) := fun j hj => (d j hj).neg
    have a := neg.subharmonic.plateau (M := -U t)
      (fun y => neg_le_neg (m (mem_univ _))) (x := x) (congrArg Neg.neg eq.symm)
    have E : EqOn U (fun _ => U t) (range i) := by
      rintro _ ⟨z,rfl⟩
      exact neg_injective (a z)
    have z := C.atOne (show (1:ℂ) ∈ sphere 0 1 by simp)
    exact (gt _ z).ne' (E.closure c continuous_const (h.dense _))
  have gap (y) (n : y ∉ B) : U t < U y := by
    by_cases a : y ∈ range i
    · obtain ⟨x,rfl⟩ := a
      exact strict x
    exact gt y (Or.resolve_left (show y ∈ B ∪ C.A by rw [← C.boundary]; exact a) n)
  have ht : t ∈ B := by by_contra n; exact (gap t n).false
  have z : U t = 0 := by
    rw [e (by rw [C.boundary]; exact Or.inl ht),transfer,ite_eq_left ht]
  refine ⟨fun y n => z ▸ gap y n,?_⟩
  rintro y ⟨hy,ny⟩
  have p := trace_lower f l y (ball_subset_closedBall hy)
  have b := Real.log_lt_log (norm_pos_iff.mpr (show y ≠ 0 from ny))
    (show ‖y‖ < 2 by simpa using hy)
  unfold innerGreen pole
  rw [sub_zero]
  linarith

/-- A Green function on the exterior and the punctured disk, agreeing on the
whole closed overlap. The pole has coefficient one. -/
theorem Cut.green (C : Cut i B) (h : Border i) (p : Peaks i) :
    ∃ (U : Y → ℝ) (g : ℂ → ℝ), Continuous U ∧ Harmonic (U ∘ i) ∧
      (∀ y ∈ B, U y = 0) ∧ (∀ y ∉ B, 0 < U y) ∧
      HarmonicOnNhd g (ball 0 2 \ {(0:ℂ)}) ∧ (∀ z ∈ ball 0 2 \ {(0:ℂ)}, 0 < g z) ∧
      Tendsto g (𝓝[≠] 0) atTop ∧ EqOn (U ∘ C.γ) g ringK ∧
      ∃ v, HarmonicOnNhd v (ball (0:ℂ) 2) ∧ ∀ z, g z = v z - pole 0 z := by
  obtain ⟨f,U,c,d,e,q⟩ := h.pole_match p C.ne C.boundary C.cb C.ca C.dis C.φ C.cφ
    C.one C.γ (C.cg.mono ringTwo) C.atTwo
  obtain ⟨a,b⟩ := C.positive h c d e q
  refine ⟨U,innerGreen f,c,d,?_,a,inner_harmonic f,b,inner_blowup f,C.agree c d e q,
    liftTrace f + (fun _ => Real.log 2),(lift_sol f).harmonicOnNhd.add (fun _ _ => harmonicAt_const _),
    fun _ => rfl⟩
  intro y hy
  rw [e (by rw [C.boundary];exact Or.inl hy),transfer,ite_eq_left hy]
