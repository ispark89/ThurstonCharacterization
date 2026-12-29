/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DiskSmoothing

@[expose] public section
open Set Filter Topology Metric Surface Surface.FiniteType Thurston Teichmuller.Extremal
noncomputable section
namespace Teichmuller.Gardiner

/-- If an intermediate circle misses the previously regular compactum,
there is room to make the transition there. No displacement estimate is
needed at this stage. -/
theorem disk_replacement_of_gap (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ e.source) (pos : SameOrientation z id e)
    {C : Set ℂ} (cp : IsCompact C) (good : ∀ w ∈ C, ChartPositive e w)
    {s : ℝ} (hs : r/2 < s) (sr : s < r) (gap : ∀ w ∈ C, dist w z ≠ s) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ w ∉ closedBall z r, f w = w) ∧
      ∀ w ∈ closedBall z (r/2) ∪ C, ChartPositive (e ∘ f) w := by
  let B := closedBall z (r/2) ∪ (C ∩ closedBall z s)
  have compact : IsCompact B := (isCompact_closedBall _ _).union
    (cp.inter_right isClosed_closedBall)
  have nonempty : B.Nonempty := ⟨z,Or.inl (mem_closedBall_self (half_pos hr).le)⟩
  obtain ⟨x,hx,mx⟩ := compact.exists_isMaxOn nonempty
    (show ContinuousOn (fun w => dist w z) B from (continuous_id.dist continuous_const).continuousOn)
  have lt : dist x z < s := by
    rcases hx with h | h
    · exact (mem_closedBall.mp h).trans_lt hs
    · exact (mem_closedBall.mp h.2).lt_of_ne (gap x h.1)
  let t := (dist x z + s) / 2
  have tp : 0 < t := by unfold t; linarith [dist_nonneg (x := x) (y := z)]
  have ts : t < s := by unfold t; linarith
  obtain ⟨f,_,off,act⟩ := smooth_disk_inside e tp ts hz pos
  refine ⟨f,fun w hw => off w (fun h => hw (closedBall_subset_closedBall sr.le h)),?_⟩
  intro w hw
  by_cases m : w ∈ closedBall z s
  · have b : w ∈ B := hw.imp_right (fun c => ⟨c,m⟩)
    exact act w (mem_closedBall.mpr ((show dist w z ≤ dist x z from mx b).trans
      (by unfold t; linarith)))
  · have c := hw.resolve_left fun h => m (closedBall_subset_closedBall hs.le h)
    apply (good w c).congr
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds m] with y hy
    exact congrArg e (off _ hy)

/-- The outstanding planar question concerns only a compact subset of the
transition annulus which meets every intermediate circle. The map is already
positive C¹ near this compactum. There is no smallness, isotopy, marking,
or prescribed derivative requirement on the correction. -/
def AnnularOverlapSmoothing : Prop :=
  ∀ (e : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (r : ℝ), 0 < r →
    closedBall z r ⊆ e.source →
    (∀ w ∈ closedBall z r, SameOrientation w id e) →
    ∀ C : Set ℂ, IsCompact C → C ⊆ closedBall z r \ ball z (r/2) →
      (∀ w ∈ C, ChartPositive e w) →
      (∀ s : ℝ, r/2 < s → s < r → ∃ w ∈ C, dist w z = s) →
      ∃ f : ℂ ≃ₜ ℂ, (∀ w ∉ closedBall z r, f w = w) ∧
        ∀ w ∈ closedBall z (r/2) ∪ C, ChartPositive (e ∘ f) w

theorem disk_replacement_of_overlap (overlap : AnnularOverlapSmoothing) :
    DiskReplacement := by
  classical
  intro e z r hr sub pos C cp inc good
  let T := C \ ball z (r/2)
  by_cases cross : ∀ s : ℝ, r/2 < s → s < r → ∃ w ∈ T, dist w z = s
  · obtain ⟨f,off,act⟩ := overlap e z r hr sub pos T (cp.diff isOpen_ball)
      (fun _ h => ⟨inc h.1,h.2⟩) (fun _ h => good _ h.1) cross
    refine ⟨f,off,fun w hw => act w ?_⟩
    by_cases m : w ∈ ball z (r/2)
    · exact Or.inl (ball_subset_closedBall m)
    · exact hw.imp_right fun h => ⟨h,m⟩
  · push Not at cross
    obtain ⟨s,hs,sr,gap⟩ := cross
    have hz := mem_closedBall_self (x := z) hr.le
    apply disk_replacement_of_gap e hr (sub hz) (pos z hz) cp good hs sr
    intro w hw eq
    exact gap w ⟨hw,fun h => hs.not_ge ((mem_ball.mp h).le.trans' eq.ge)⟩ eq


attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- Smoothability is invariant under adding or forgetting any finite
set of marked points, with no genus restriction. -/
theorem relative_smoothing_iff_unmarked (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g) :
    (∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P) ↔
    (∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap ∅) := by
  constructor
  · rintro ⟨v,c,H,hH⟩
    exact ⟨v,c,⟨H.toHomotopy,fun _ _ h => h.elim⟩,hH⟩
  · rintro ⟨v,c,iso⟩
    exact relative_smoothing fin ft v c iso

theorem relative_smoothing_of_overlap (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (overlap : AnnularOverlapSmoothing) :
    ∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P :=
  relative_smoothing_of_planar M N fin ft (disk_replacement_of_overlap overlap).controlled

theorem initial_qc_of_overlap (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (overlap : AnnularOverlapSmoothing) : ∃ K : ℝ, RepresentsQC M N K :=
  initial_qc_of_planar M N fin ft (disk_replacement_of_overlap overlap).controlled

/-- For a punctured sphere of negative Euler characteristic, the initial
map and the minimizing solution exist for arbitrary markings. -/
theorem minimum_solution_sphere (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (sph : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0)
    (marks : 3 ≤ P.ncard) : ∃ a : MarkedSolution M N, a.Extremal := by
  obtain ⟨K,rep⟩ := initial_qc_sphere M N fin sph
  have neg : Negative S P := sph.elim (fun h => Or.inl ⟨h,marks⟩)
    (fun h => Or.inr ⟨0,h,by unfold IsHyperbolicType; omega⟩)
  exact minimum_solution_of_negative_finite_type fin neg rep

/-- Attainment is a corollary. The distance still uses the infimum. -/
theorem inf_is_min_sphere (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (sph : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0)
    (marks : 3 ≤ P.ncard) : IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) := by
  obtain ⟨K,rep⟩ := initial_qc_sphere M N fin sph
  have neg : Negative S P := sph.elim (fun h => Or.inl ⟨h,marks⟩)
    (fun h => Or.inr ⟨0,h,by unfold IsHyperbolicType; omega⟩)
  exact inf_is_min_of_negative_finite_type fin neg rep

theorem inf_is_min_of_unmarked_qc (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P)
    (ex : ∃ K : ℝ, RepresentsQC (M.remark ∅) (N.remark ∅) K) :
    IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) := by
  have ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g :=
    neg.imp And.left (fun ⟨g,h,_⟩ => ⟨g,h⟩)
  obtain ⟨K,rep⟩ := (initial_qc_iff_unmarked (M := M) (N := N) fin ft).mpr ex
  exact inf_is_min_of_negative_finite_type fin neg rep

end Teichmuller.Gardiner
end
