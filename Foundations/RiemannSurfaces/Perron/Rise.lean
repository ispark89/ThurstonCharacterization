/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Envelope
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {u : ℕ → X → ℝ}

def FiniteAt (u : ℕ → X → ℝ) (x : X) := BddAbove (range fun n => u n x)

/-- On an exhaustion only the tail needs to be harmonic in a fixed neighborhood. -/
structure Rise (u : ℕ → X → ℝ) : Prop where
  mono : Monotone u
  local_tail : ∀ e ∈ atlas ℂ X, ∀ z ∈ e.target, ∃ r : ℝ, 0 < r ∧
    ball z r ⊆ e.target ∧ ∀ᶠ n in atTop, HarmonicOnNhd (u n ∘ e.symm) (ball z r)

lemma spread {v : ℕ → ℂ → ℝ} (m : Monotone v) {z w : ℂ} {r : ℝ}
    (p : 0 < r) (d : ∀ᶠ n in atTop, HarmonicOnNhd (v n) (ball z r))
    (h : w ∈ ball z (r/2)) (b : BddAbove (range fun n => v n z)) :
    BddAbove (range fun n => v n w) := by
  obtain ⟨N,a⟩ := eventually_atTop.1 d
  obtain ⟨M,t⟩ := b
  have j (n) : v n z ≤ M := t (mem_range_self n)
  have mp : 0 < M - v N z + 1 := by linarith [j N]
  refine ⟨v N w + 3*(M-v N z+1),?_⟩
  rintro _ ⟨n,rfl⟩
  rcases le_total n N with l|l
  · linarith [m l w]
  have q := harnack (a N le_rfl) (a n l) p mp (fun x _ => m l x) (by linarith [j n]) h
  linarith

lemma Rise.stable (a : Rise u) (x : X) : ∀ᶠ y in 𝓝 x, FiniteAt u x ↔ FiniteAt u y := by
  let e := chartAt ℂ x
  have s : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨r,p,_,d⟩ := a.local_tail e (chart_mem_atlas ℂ x) _ (e.map_source s)
  let v (n : ℕ) := u n ∘ e.symm
  have m : Monotone v := fun _ _ l z => a.mono l _
  filter_upwards [e.open_source.mem_nhds s,(e.continuousAt s)
    (ball_mem_nhds _ (show 0 < r/2/2 by positivity))] with y hy h
  change e y ∈ ball (e x) (r/2/2) at h
  have k : ball (e y) (r/2) ⊆ ball (e x) r := by
    intro t ht
    exact mem_ball.mpr (by linarith [dist_triangle t (e y) (e x),mem_ball.mp ht,mem_ball.mp h])
  have q : FiniteAt v (e x) ↔ FiniteAt v (e y) := by
    constructor
    · exact spread m p d (ball_subset_ball (by linarith : r/2/2 ≤ r/2) h)
    exact spread m (half_pos p) (d.mono fun _ dn => dn.mono k) (mem_ball'.mpr (mem_ball.mp h))
  simpa only [FiniteAt,v,Function.comp_apply,e.left_inv s,e.left_inv hy] using q

lemma Rise.clopen (a : Rise u) : IsClopen {x | FiniteAt u x} := by
  constructor
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [a.stable x] with y hy
    exact fun b => hx (hy.mpr b)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [a.stable x] with y hy
  exact hy.mp hx

def limitOf (u : ℕ → X → ℝ) (x : X) := ⨆ n, u n x

omit [ChartedSpace ℂ X] in
lemma local_estimate (a : Monotone u) (b : ∀ x, FiniteAt u x)
    {e : OpenPartialHomeomorph X ℂ} {z : ℂ} {r : ℝ} (p : 0 < r)
    (d : ∀ᶠ n in atTop, HarmonicOnNhd (u n ∘ e.symm) (ball z r))
    {ε : ℝ} (ep : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ ball z (r/2),
      u n (e.symm w) ≤ limitOf u (e.symm w) ∧
      limitOf u (e.symm w) < u n (e.symm w) + ε := by
  have m (x : X) : Monotone (fun n => u n x) := fun _ _ l => a l x
  have L (x : X) : Tendsto (fun n => u n x) atTop (𝓝 (limitOf u x)) :=
    tendsto_atTop_ciSup (m x) (b x)
  have t : 0 < ε/4 := by positivity
  filter_upwards [d,(L (e.symm z)).eventually
    (lt_mem_nhds (sub_lt_self (limitOf u (e.symm z)) t))] with n dn j
  intro w hw
  refine ⟨(m _).ge_of_tendsto (L _) n,?_⟩
  have h : limitOf u (e.symm w) ≤ u n (e.symm w) + 3*(ε/4) := by
    apply le_of_tendsto (L _)
    filter_upwards [d,eventually_ge_atTop n] with k dk nk
    have q := harnack dn dk p t (fun y _ => a nk (e.symm y))
      (by simp only [Function.comp_apply]; linarith [(m _).ge_of_tendsto (L (e.symm z)) k]) hw
    simp only [Function.comp_apply] at q
    linarith
  linarith

theorem Rise.converges (a : Rise u) (b : ∀ x, FiniteAt u x) :
    Harmonic (limitOf u) ∧ TendstoLocallyUniformly u (limitOf u) atTop := by
  constructor
  · intro e he z hz
    obtain ⟨r,p,s,d⟩ := a.local_tail e he z hz
    apply harmonic_of_approx (R := r/2) (half_pos p)
    intro ε ep
    obtain ⟨n,dn,h⟩ := (d.and (local_estimate a.mono b p d ep)).exists
    exact ⟨_,dn.mono (ball_subset_ball (by linarith : r/2 ≤ r)),
      fun w hw => ⟨(h w hw).1,(h w hw).2.le⟩⟩
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε ep x
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨r,p,_,d⟩ := a.local_tail e (chart_mem_atlas ℂ x) _ (e.map_source hx)
  refine ⟨_,inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx) (ball_mem_nhds _ (half_pos p))),?_⟩
  filter_upwards [local_estimate a.mono b p d ep] with n h
  rintro y ⟨hy,m⟩
  have j := h (e y) m
  rw [e.left_inv hy] at j
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr j.1)]
  linarith [j.2]

theorem Rise.dichotomy [PreconnectedSpace X] (a : Rise u) :
    (Harmonic (limitOf u) ∧ TendstoLocallyUniformly u (limitOf u) atTop) ∨
    ∀ x, Tendsto (fun n => u n x) atTop atTop := by
  by_cases h : ∃ x, FiniteAt u x
  · exact Or.inl (a.converges (fun x => show x ∈ {x | FiniteAt u x} by
      rw [a.clopen.eq_univ h]; trivial))
  right
  intro x
  apply (show Monotone (fun n => u n x) from fun _ _ m => a.mono m x).tendsto_atTop_atTop
  intro b
  by_contra! n
  exact h ⟨x,b,by rintro _ ⟨k,rfl⟩; exact (n k).le⟩
