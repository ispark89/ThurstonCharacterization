/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.CompleteIntervals

/-! A transverse interval through an aperiodic regular trajectory can be
shrunk to force an arbitrarily prescribed lower bound on its first return
times. This is the local shrinking step of Hubbard's long rectangles. -/
@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P}
  {D : Set ℂ} {f : ℂ → X}

/-- A regular nonreturning segment of length L admits a transverse
neighborhood with no returns before L. Compactness treats the middle
and far end, and local injectivity treats arbitrarily small times. -/
theorem no_short_return_near {y L : ℝ} (lp : 0 < L)
    (op : IsOpen D) (nd : NaturalDevelopment q D f)
    (seg : ∀ t ∈ Icc 0 L, xy t y ∈ D)
    (miss : ∀ t ∈ Ioc 0 L, f (xy t y) ≠ f (xy 0 y)) :
    ∃ r > 0, ∀ u ∈ Metric.ball y r, ∀ v ∈ Metric.ball y r, ∀ t ∈ Ioc 0 L,
      f (xy t u) ≠ f (xy 0 v) := by
  obtain ⟨W,wo,yw,wd,inj⟩ := nd.locally_injective q op (seg 0 ⟨le_rfl,lp.le⟩)
  let F : ℝ × ℝ → ℂ := fun p => xy p.1 p.2
  have fc : Continuous F := by unfold F xy; fun_prop
  obtain ⟨U,V,uo,vo,uz,vz,sub⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_singleton (wo.preimage fc)
    (show ({0} : Set ℝ) ×ˢ ({y} : Set ℝ) ⊆ F ⁻¹' W from by
      rintro ⟨t,x⟩ ⟨ht,hx⟩; simp only [mem_singleton_iff] at ht hx
      subst t; subst x; exact yw)
  obtain ⟨d,dp,du⟩ := Metric.isOpen_iff.mp uo 0 (uz (mem_singleton 0))
  obtain ⟨s,sp,sv⟩ := Metric.isOpen_iff.mp vo y (vz (mem_singleton y))
  let δ := min (d/2) (L/2)
  have δp : 0 < δ := lt_min (by linarith) (by linarith)
  have δl : δ ≤ L := (min_le_right _ _).trans (by linarith)
  let G : ℝ × (ℝ × ℝ) → ℂ × ℂ := fun p => (xy p.1 p.2.1,xy 0 p.2.2)
  have gc : Continuous G := by unfold G xy; fun_prop
  let O := (D ×ˢ D) ∩ {p : ℂ × ℂ | f p.1 ≠ f p.2}
  have oo : IsOpen O := by
    have od := op.prod op
    have cf := nd.hol.continuousOn
    have ca : ContinuousOn (fun p : ℂ × ℂ => f p.1) (D ×ˢ D) :=
      cf.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have cb : ContinuousOn (fun p : ℂ × ℂ => f p.2) (D ×ˢ D) :=
      cf.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have ca' : ContinuousOn (fun p : ℂ × ℂ => (f p.1,f p.2)) (D ×ˢ D) := ca.prodMk cb
    exact ca'.isOpen_inter_preimage od isClosed_diagonal.isOpen_compl
  have all : Icc δ L ×ˢ ({(y,y)} : Set (ℝ × ℝ)) ⊆ G ⁻¹' O := by
    rintro ⟨t,uv⟩ ⟨ht,huv⟩
    change uv = (y,y) at huv
    subst uv
    exact ⟨⟨seg t ⟨δp.le.trans ht.1,ht.2⟩,seg 0 ⟨le_rfl,lp.le⟩⟩,
      miss t ⟨δp.trans_le ht.1,ht.2⟩⟩
  obtain ⟨M,N,_,no,hm,hn,cover⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (oo.preimage gc) all
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp no (y,y) (hn (mem_singleton (y,y)))
  refine ⟨min s r,lt_min sp rp,fun u hu v hv t ht => ?_⟩
  have us : u ∈ Metric.ball y s := Metric.ball_subset_ball (min_le_left _ _) hu
  have vs : v ∈ Metric.ball y s := Metric.ball_subset_ball (min_le_left _ _) hv
  by_cases lt : t < δ
  · have td : t < d := lt.trans_le ((min_le_left _ _).trans (by linarith))
    have tu : t ∈ U := du (by simpa [Real.dist_eq,abs_of_pos ht.1] using td)
    have zu : xy t u ∈ W := sub (show (t,u) ∈ U ×ˢ V from ⟨tu,sv us⟩)
    have zv : xy 0 v ∈ W := sub (show (0,v) ∈ U ×ˢ V from ⟨uz (mem_singleton 0),sv vs⟩)
    intro eq
    have equal := congrArg Complex.re (inj zu zv eq)
    exact ht.1.ne' (by simpa [xy] using equal)
  · have uv : (u,v) ∈ Metric.ball (y,y) r := by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt ((Metric.ball_subset_ball (min_le_right _ _) hu) : dist u y < r)
        ((Metric.ball_subset_ball (min_le_right _ _) hv) : dist v y < r)
    exact (cover (show (t,(u,v)) ∈ M ×ˢ N from ⟨hm ⟨le_of_not_gt lt,ht.2⟩,hr uv⟩)).2

end Teichmuller.Hubbard
