/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Rise
public import Foundations.RiemannSurfaces.Perron.Glue
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {u : ℕ → X → ℝ}
variable {e : OpenPartialHomeomorph X ℂ} {x : X} {r : ℝ}

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
lemma finite_shift (v : ℕ → X → ℝ) (s : X → ℝ) (x : X) :
    FiniteAt (fun n y => v n y + s y) x ↔ FiniteAt v x := by
  constructor
  · rintro ⟨M,b⟩
    refine ⟨M - s x,?_⟩
    rintro _ ⟨k,rfl⟩
    exact le_sub_iff_add_le.mpr (b (mem_range_self k))
  rintro ⟨M,b⟩
  refine ⟨M + s x,?_⟩
  rintro _ ⟨k,rfl⟩
  exact add_le_add_left (show v k x ≤ M from b (mem_range_self k)) _

omit [ChartedSpace ℂ X] in
lemma chart_stable (a : Monotone u) (s : x ∈ e.source) (p : 0 < r)
    (d : ∀ᶠ n in atTop, HarmonicOnNhd (u n ∘ e.symm) (ball (e x) r)) :
    ∀ᶠ y in 𝓝 x, FiniteAt u x ↔ FiniteAt u y := by
  let v (n : ℕ) := u n ∘ e.symm
  have m : Monotone v := fun _ _ l z => a l _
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

omit [ChartedSpace ℂ X] in
lemma local_limit (a : Monotone u) (b : ∀ x, FiniteAt u x) {z : ℂ} (p : 0 < r)
    (d : ∀ᶠ n in atTop, HarmonicOnNhd (u n ∘ e.symm) (ball z r)) :
    HarmonicAt (limitOf u ∘ e.symm) z := by
  apply harmonic_of_approx (R := r/2) (half_pos p)
  intro ε ep
  obtain ⟨n,dn,h⟩ := (d.and (local_estimate a b p d ep)).exists
  exact ⟨_,dn.mono (ball_subset_ball (by linarith : r/2 ≤ r)),
    fun w hw => ⟨(h w hw).1,(h w hw).2.le⟩⟩

/-- At the pole the value stored is the regular part, since Lean sets log 0 = 0. -/
structure GreenRise (u : ℕ → X → ℝ) (e : OpenPartialHomeomorph X ℂ) : Prop where
  mono : Monotone u
  center : (0:ℂ) ∈ e.target
  off : ∀ j ∈ atlas ℂ X, ∀ z ∈ j.target, j.symm z ≠ e.symm 0 →
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, HarmonicOnNhd (u n ∘ j.symm) (ball z R)
  regular : ∃ R : ℝ, 0 < R ∧ ball 0 R ⊆ e.target ∧
    ∀ᶠ n in atTop, HarmonicOnNhd ((u n ∘ e.symm) + pole 0) (ball 0 R)

def adjusted (u : ℕ → X → ℝ) (e : OpenPartialHomeomorph X ℂ) (n : ℕ) (x : X) :=
  u n x + pole 0 (e x)

lemma GreenRise.adjust (a : GreenRise u e) :
    Monotone (adjusted u e) ∧ ∃ R : ℝ, 0 < R ∧ ball 0 R ⊆ e.target ∧
      ∀ᶠ n in atTop, HarmonicOnNhd (adjusted u e n ∘ e.symm) (ball 0 R) := by
  obtain ⟨R,p,s,d⟩ := a.regular
  refine ⟨fun _ _ l y => add_le_add_left (a.mono l y) _,R,p,s,?_⟩
  filter_upwards [d] with n h
  intro z hz
  apply (harmonicAt_congr_nhds _).mpr (h z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  simp [adjusted,e.right_inv (s hw)]

lemma GreenRise.clopen (a : GreenRise u e) : IsClopen {x | FiniteAt u x} := by
  have stable (x : X) : ∀ᶠ y in 𝓝 x, FiniteAt u x ↔ FiniteAt u y := by
    by_cases n : x = e.symm 0
    · subst x
      obtain ⟨m,R,p,_,d⟩ := a.adjust
      have q := chart_stable m (e.map_target a.center) p (by rwa [e.right_inv a.center])
      filter_upwards [q] with y hy
      exact (finite_shift u (fun t => pole 0 (e t)) _).symm.trans
        (hy.trans (finite_shift u (fun t => pole 0 (e t)) _))
    let j := chartAt ℂ x
    have s : x ∈ j.source := mem_chart_source ℂ x
    obtain ⟨R,p,d⟩ := a.off j (chart_mem_atlas ℂ x) (j x) (j.map_source s)
      (by rwa [j.left_inv s])
    exact chart_stable a.mono s p d
  constructor
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [stable x] with y hy
    exact fun b => hx (hy.mpr b)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [stable x] with y hy
  exact hy.mp hx

lemma GreenRise.regular_limit (a : GreenRise u e) (b : ∀ x, FiniteAt u x) :
    ∃ R : ℝ, 0 < R ∧ ball 0 R ⊆ e.target ∧
      HarmonicOnNhd ((limitOf u ∘ e.symm) + pole 0) (ball 0 R) := by
  obtain ⟨m,R,p,s,d⟩ := a.adjust
  have ba (x : X) : FiniteAt (adjusted u e) x :=
    (finite_shift u (fun t => pole 0 (e t)) _).mpr (b x)
  have eq (x : X) : limitOf (adjusted u e) x = limitOf u x + pole 0 (e x) := by
    have l : Tendsto (fun n => u n x) atTop (𝓝 (limitOf u x)) :=
      tendsto_atTop_ciSup (fun _ _ h => a.mono h x) (b x)
    exact tendsto_nhds_unique (tendsto_atTop_ciSup
      (show Monotone (fun n => adjusted u e n x) from fun _ _ h => m h x) (ba x))
      (l.add_const (pole 0 (e x)))
  refine ⟨R,p,s,?_⟩
  intro w hw
  obtain ⟨r,rp,i⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
  have v := local_limit (e := e) m ba rp (d.mono fun _ h => h.mono i)
  apply (harmonicAt_congr_nhds _).mp v
  filter_upwards [isOpen_ball.mem_nhds hw] with z hz
  simp only [Function.comp_apply,eq,e.right_inv (s hz),Pi.add_apply]

theorem GreenRise.dichotomy [PreconnectedSpace X] (a : GreenRise u e) :
    (HarmonicOff (limitOf u) (e.symm 0) ∧
      (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (limitOf u x))) ∧
      (∃ R : ℝ, 0 < R ∧ ball 0 R ⊆ e.target ∧
        HarmonicOnNhd ((limitOf u ∘ e.symm) + pole 0) (ball 0 R))) ∨
    ∀ x, Tendsto (fun n => u n x) atTop atTop := by
  by_cases h : ∃ x, FiniteAt u x
  · have b (x : X) : FiniteAt u x := by
      change x ∈ {x | FiniteAt u x}
      rw [a.clopen.eq_univ h]
      trivial
    refine Or.inl ⟨?_,fun x => tendsto_atTop_ciSup (fun _ _ l => a.mono l x) (b x),
      a.regular_limit b⟩
    intro j hj z hz n
    obtain ⟨r,p,d⟩ := a.off j hj z hz n
    exact local_limit a.mono b p d
  right
  intro x
  apply (show Monotone (fun n => u n x) from fun _ _ m => a.mono m x).tendsto_atTop_atTop
  intro b
  by_contra! n
  exact h ⟨x,b,by rintro _ ⟨k,rfl⟩; exact (n k).le⟩
