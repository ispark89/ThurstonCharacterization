/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Dirichlet
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
variable {e j : OpenPartialHomeomorph X ℂ} {c z : ℂ} {R : ℝ}

lemma change_analytic (he : e ∈ atlas ℂ X) (hj : j ∈ atlas ℂ X)
    (hz : z ∈ j.target) (hy : j.symm z ∈ e.source) :
    AnalyticAt ℂ (e ∘ j.symm) z := by
  have a := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) hj
  have b := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) he
  have d : ContDiffOn ℂ ω (e ∘ j.symm) (j.symm.trans e).source :=
    fun w hw => ((IsManifold.compatible_of_mem_maximalAtlas a b).1 w ⟨hw,w,rfl⟩).mono (fun v hv => ⟨hv,v,rfl⟩)
  exact (d.contDiffAt ((j.symm.trans e).open_source.mem_nhds ⟨hz,hy⟩)).analyticAt

lemma change_harmonic {g : X → ℝ} (he : e ∈ atlas ℂ X) (hj : j ∈ atlas ℂ X)
    (hz : z ∈ j.target) (hy : j.symm z ∈ e.source)
    (h : e (j.symm z) ∈ ball c R)
    (d : HarmonicOnNhd (g ∘ e.symm) (ball c R)) :
    HarmonicAt (g ∘ j.symm) z := by
  obtain ⟨F,a,b⟩ := d.exists_analyticOnNhd_ball_re_eq
  have t := change_analytic he hj hz hy
  have q := AnalyticAt.comp (f := e ∘ j.symm) (a _ h) t
  apply (harmonicAt_congr_nhds _).mp q.harmonicAt_re
  filter_upwards [t.continuousAt (isOpen_ball.mem_nhds h),
    (j.symm.continuousAt hz) (e.open_source.mem_nhds hy)] with w hw hw'
  exact (b hw).trans (congrArg g (e.left_inv hw'))

lemma mean_of_local {u : ℂ → ℝ} {D : Set ℂ} (cu : ContinuousOn u D)
    (m : LocalMean u D) : Submean u D := by
  intro x r p s
  have d := disk_solution p (cu.mono (sphere_subset_closedBall.trans s))
  have C := d.continuousOn
  rw [closure_ball x p.ne'] at C
  have le := maximum (isCompact_closedBall x r) isOpen_ball ball_subset_closedBall
    (cu.mono s) (fun y hy => m y (s (ball_subset_closedBall hy))) C d.harmonicOnNhd
    (fun _ h => (disk_out h.2).symm.le) (mem_closedBall_self p.le)
  have eq : circleAverage (disk x r u) x r = disk x r u x :=
    InnerProductSpace.HarmonicContOnCl.circleAverage_eq (by rwa [abs_of_pos p])
  rw [← eq] at le
  apply le.trans_eq
  apply circleAverage_congr_sphere
  rw [abs_of_pos p]
  exact fun _ hy => disk_out (fun h => (mem_ball.mp h).ne (mem_sphere.mp hy))

theorem Subharmonic.replace [T2Space X] {u : X → ℝ} (hu : Subharmonic u)
    (he : e ∈ atlas ℂ X) (rp : 0 < R) (s : closedBall c R ⊆ e.target) :
    ∃ g : X → ℝ, Subharmonic g ∧ HarmonicOnNhd (g ∘ e.symm) (ball c R) ∧
      EqOn g u (e.symm '' ball c R)ᶜ ∧ ∀ y, u y ≤ g y := by
  let W := e.symm '' ball c R
  let T := e.symm '' closedBall c R
  let f := u ∘ e.symm
  let g (y : X) := if y ∈ W then disk c R f (e y) else u y
  have out : EqOn g u Wᶜ := by intro y hy; simp [g,show y ∉ W from hy]
  have sb := ball_subset_closedBall.trans s
  have ow : IsOpen W := e.symm.isOpen_image_of_subset_source isOpen_ball sb
  have ct : IsClosed T := ((isCompact_closedBall c R).image_of_continuousOn
    (e.continuousOn_symm.mono s)).isClosed
  have src : T ⊆ e.source := image_subset_iff.mpr (fun _ h => e.map_target (s h))
  have maps : MapsTo e T (closedBall c R) := by
    rintro _ ⟨w,hw,rfl⟩
    rwa [e.right_inv (s hw)]
  have eq : EqOn (g ∘ e.symm) (disk c R f) (closedBall c R) := by
    intro w hw
    simp only [Function.comp_apply,g,e.right_inv (s hw)]
    split
    · rfl
    · next n => exact (disk_out (f := f) (fun a => n ⟨w,a,rfl⟩)).symm
  have cf := (hu.cont.comp_continuousOn e.continuousOn_symm).mono s
  have d := disk_solution rp (cf.mono sphere_subset_closedBall)
  have C := d.continuousOn
  rw [closure_ball c rp.ne'] at C
  have cg : Continuous g := by
    have A : ContinuousOn g T := by
      apply (C.comp (e.continuousOn.mono src) maps).congr
      intro y hy
      simpa only [Function.comp_apply,e.left_inv (src hy)] using eq (maps hy)
    rw [← continuousOn_univ]
    apply (A.union_of_isClosed (hu.cont.continuousOn.congr out) ct ow.isClosed_compl).mono
    intro y _
    by_cases h : y ∈ W
    · exact Or.inl (image_mono ball_subset_closedBall h)
    exact Or.inr h
  have dg : HarmonicOnNhd (g ∘ e.symm) (ball c R) := by
    intro w hw
    apply (harmonicAt_congr_nhds _).mpr (d.harmonicOnNhd w hw)
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    exact eq (ball_subset_closedBall ht)
  have le (y) : u y ≤ g y := by
    by_cases h : y ∈ W
    · obtain ⟨w,hw,rfl⟩ := h
      change f w ≤ (g ∘ e.symm) w
      rw [eq (ball_subset_closedBall hw)]
      exact comparison rp cf (fun t r p a => hu.mean e he t r p (a.trans sb))
        d (fun _ h => (disk_out (fun a => (mem_ball.mp a).ne (mem_sphere.mp h))).symm.le) hw
    exact (out h).symm.le
  refine ⟨g,⟨cg,?_⟩,dg,out,le⟩
  intro j hj
  have cj := cg.comp_continuousOn j.continuousOn_symm
  apply mean_of_local cj
  intro w hw
  by_cases h : j.symm w ∈ W
  · let O := j.target ∩ j.symm ⁻¹' W
    have op : IsOpen O := j.continuousOn_symm.isOpen_inter_preimage j.open_target ow
    apply local_of_harmonic op _ w ⟨hw,h⟩
    rintro t ⟨ht,q⟩
    obtain ⟨v,hv,a⟩ := q
    apply change_harmonic he hj ht _ _ dg
    · rw [← a]
      exact e.map_target (sb hv)
    · rw [← a,e.right_inv (sb hv)]
      exact hv
  have m : LocalMean (u ∘ j.symm) j.target := by
    intro t ht V v
    obtain ⟨r,p,b⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem v (j.open_target.mem_nhds ht))
    exact ⟨r,p,b.trans inter_subset_left,hu.mean j hj t r p (b.trans inter_subset_right)⟩
  exact join_mean (x := w) (u := u ∘ j.symm) (h := g ∘ j.symm) j.open_target
    (Subset.refl _) (hu.cont.comp_continuousOn j.continuousOn_symm) m cj
    (fun v => le (j.symm v)) hw (out h)

/-- Hubbard I, 1.2.2–1.2.3. Closure is an implication. Existence of the
continuous harmonic modification is supplied by disk integration. -/
theorem perron [T2Space X] {S : Set (X → ℝ)}
    (ne : S.Nonempty) (bd : ∃ M : ℝ, ∀ f ∈ S, ∀ x, |f x| ≤ M)
    (sh : ∀ f ∈ S, Subharmonic f)
    (join : ∀ f ∈ S, ∀ g ∈ S, (fun x => max (f x) (g x)) ∈ S)
    (closed : ∀ e ∈ atlas ℂ X, ∀ c R, 0 < R → closedBall c R ⊆ e.target →
      ∀ f ∈ S, ∀ g : X → ℝ, Continuous g → HarmonicOnNhd (g ∘ e.symm) (ball c R) →
        EqOn g f (e.symm '' ball c R)ᶜ → g ∈ S) :
    Harmonic (envelope S) := by
  apply Family.harmonic_envelope
  refine ⟨ne,bd,sh,join,?_⟩
  intro e he c R rp s f hf
  obtain ⟨g,hg,d,eq,_⟩ := (sh f hf).replace he rp s
  exact ⟨g,closed e he c R rp s f hf g hg.cont d eq,d,eq⟩
