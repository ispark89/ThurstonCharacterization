/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Border
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron
variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
variable {i : X → Y} {V : Set Y} {P : Y → ℝ} {a : ℝ}

/-- Local harmonic data, cut off below on the edge of the coordinate patch. -/
def clip (V : Set Y) (P : Y → ℝ) (a : ℝ) (t : Y) :=
  if t ∈ V then max a (P t) else a

lemma clip_cont (c : ContinuousOn P (closure V)) (bd : ∀ t ∈ frontier V, P t ≤ a) :
    Continuous (clip V P a) := by
  have l : ContinuousOn (clip V P a) (closure V) := by
    apply (ContinuousOn.sup (continuousOn_const (c := a)) c).congr
    intro t ht
    change clip V P a t = max a (P t)
    by_cases h : t ∈ V
    · simp [clip,h]
    simp [clip,h,max_eq_left (bd t ⟨ht,fun j => h (interior_subset j)⟩)]
  have r : ContinuousOn (clip V P a) (interior V)ᶜ := by
    apply (continuousOn_const (c := a)).congr
    intro t ht
    by_cases h : t ∈ V
    · simp [clip,h,max_eq_left (bd t ⟨subset_closure h,ht⟩)]
    simp [clip,h]
  rw [← continuousOn_univ]
  apply (l.union_of_isClosed r isClosed_closure isOpen_interior.isClosed_compl).mono
  intro t _
  by_cases h : t ∈ interior V
  · exact Or.inl (subset_closure (interior_subset h))
  exact Or.inr h

def HarmonicPatch (i : X → Y) (V : Set Y) (P : Y → ℝ) : Prop :=
  ∀ j ∈ atlas ℂ X, HarmonicOnNhd (P ∘ i ∘ j.symm) (j.target ∩ (i ∘ j.symm) ⁻¹' V)

lemma clip_sub (ci : Continuous i) (c : ContinuousOn P (closure V))
    (bd : ∀ t ∈ frontier V, P t ≤ a) (d : HarmonicPatch i V P) :
    Subharmonic (clip V P a ∘ i) := by
  have co := (clip_cont c bd).comp ci
  refine ⟨co,?_⟩
  intro j hj
  let g := (clip V P a ∘ i) ∘ j.symm
  have cg : ContinuousOn g j.target := co.comp_continuousOn j.continuousOn_symm
  apply mean_of_local cg
  intro z hz
  have lo (w) : a ≤ g w := by
    simp only [g,Function.comp_apply,clip]
    split
    · exact le_max_left _ _
    exact le_rfl
  by_cases h : g z = a
  · exact join_mean (x := z) (u := fun _ => a) (h := g) j.open_target (Subset.refl _)
      continuousOn_const (local_of_harmonic j.open_target (fun _ _ => harmonicAt_const a))
      cg lo hz h
  let W := j.target ∩ g ⁻¹' Ioi a
  have op : IsOpen W := cg.isOpen_inter_preimage j.open_target isOpen_Ioi
  have incl : W ⊆ j.target ∩ (i ∘ j.symm) ⁻¹' V := by
    rintro w ⟨hw,m⟩
    refine ⟨hw,?_⟩
    change a < g w at m
    by_contra n
    change i (j.symm w) ∉ V at n
    simp [g,clip,n] at m
  apply local_of_harmonic op _ z ⟨hz,(lo z).lt_of_ne (Ne.symm h)⟩
  intro w hw
  apply (harmonicAt_congr_nhds _).mpr (d j hj w (incl hw))
  filter_upwards [op.mem_nhds hw] with t ht
  have n : i (j.symm t) ∈ V := (incl ht).2
  have m : a < g t := ht.2
  simp [g,clip,n] at m
  simp [g,clip,n,max_eq_right m.le]

def ExteriorCharts (i : X → Y) : Prop :=
  ∀ y ∉ range i, ∃ (V : Set Y) (φ : Y → ℂ) (b : ℂ), IsOpen V ∧ y ∈ V ∧
    ContinuousOn φ (closure V) ∧ φ y ≠ b ∧
    (∀ t ∈ closure V, t ≠ y → dist (φ y) b < dist (φ t) b) ∧
    ∀ j ∈ atlas ℂ X, AnalyticOnNhd ℂ (φ ∘ i ∘ j.symm) (j.target ∩ (i ∘ j.symm) ⁻¹' V)

variable [CompactSpace Y]

lemma local_peak (ci : Continuous i) {y : Y} (o : IsOpen V) (hy : y ∈ V)
    (c : ContinuousOn P (closure V)) (d : HarmonicPatch i V P)
    (zero : P y = 0) (neg : ∀ t ∈ closure V, t ≠ y → P t < 0) :
    ∃ Q : Y → ℝ, Continuous Q ∧ Subharmonic (Q ∘ i) ∧ Q y = 0 ∧
      ∀ t ∉ range i, t ≠ y → Q t < 0 := by
  have cut : ∃ a : ℝ, a < 0 ∧ ∀ t ∈ frontier V, P t ≤ a := by
    by_cases h : (frontier V).Nonempty
    · obtain ⟨w,hw,b⟩ := isClosed_frontier.isCompact.exists_isMaxOn h
        (c.mono frontier_subset_closure)
      exact ⟨P w,neg w hw.1 (fun e => hw.2 (by rw [o.interior_eq,e];exact hy)),
        fun _ ht => b ht⟩
    exact ⟨-1,by norm_num,fun t ht => (h ⟨t,ht⟩).elim⟩
  obtain ⟨a,n,bd⟩ := cut
  refine ⟨_,clip_cont c bd,clip_sub ci c bd d,by simp [clip,hy,zero,n.le],?_⟩
  intro t _ ne
  unfold clip
  split
  · next h => exact max_lt n (neg t (subset_closure h) ne)
  exact n

theorem ExteriorCharts.peaks (ex : ExteriorCharts i) (ci : Continuous i) : Peaks i := by
  intro y n
  obtain ⟨V,φ,b,o,hy,c,nz,gap,an⟩ := ex y n
  let P (t : Y) := Real.log ‖φ y-b‖ - Real.log ‖φ t-b‖
  have p (t) (ht : t ∈ closure V) : 0 < ‖φ t-b‖ := by
    by_cases a : t = y
    · rw [a]; exact norm_pos_iff.mpr (sub_ne_zero.mpr nz)
    rw [← dist_eq_norm]
    exact dist_nonneg.trans_lt (gap t ht a)
  apply local_peak (P := P) ci o hy
  · exact continuousOn_const.sub ((c.sub continuousOn_const).norm.log (fun t h => (p t h).ne'))
  · intro j hj z hz
    have a : AnalyticAt ℂ (fun w => φ (i (j.symm w))-b) z := (an j hj z hz).sub analyticAt_const
    exact (harmonicAt_const _).sub (a.harmonicAt_log_norm
      (norm_pos_iff.mp (p _ (subset_closure hz.2))))
  · simp [P]
  intro t ht ne
  apply sub_neg.mpr
  apply Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr nz))
  simpa only [dist_eq_norm] using gap t ht ne

theorem ExteriorCharts.dirichlet [T2Space X] [T2Space Y] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ) ω X] (ex : ExteriorCharts i) (h : Border i)
    {f : Y → ℝ} (cf : ContinuousOn f (range i)ᶜ) :
    ∃! U : Y → ℝ, Continuous U ∧ Harmonic (U ∘ i) ∧ EqOn U f (range i)ᶜ := by
  obtain ⟨U,c,d,e⟩ := h.dirichlet (ex.peaks h.emb.continuous) cf
  exact ⟨U,⟨c,d,e⟩,fun V v => h.unique v.1 c v.2.1 d (v.2.2.trans e.symm)⟩
