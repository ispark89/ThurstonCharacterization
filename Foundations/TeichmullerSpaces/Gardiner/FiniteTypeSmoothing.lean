/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.ExistenceAssembly
public import Foundations.TeichmullerSpaces.Gardiner.SmoothFilling
public import Foundations.TeichmullerSpaces.Gardiner.ArcCorrection
public import Foundations.TeichmullerSpaces.Gardiner.SmoothConnector

@[expose] public section
open Set Filter Metric Topology Function Surface Surface.Disk Thurston
open scoped unitInterval Real
noncomputable section
namespace Teichmuller.Gardiner

/-! # Relative C¹ smoothing and existence of an initial representative

Regularize one intermediate circle and fill it. Old regular points inside
the circle are covered by the new filling. The germ outside is unchanged.
No restriction on the radii met by the protected compactum is necessary. -/

open Surface.FiniteType Teichmuller.Extremal

theorem openArcSmoothing : OpenArcSmoothing :=
  open_arc_of_connector smooth_connector

theorem diskReplacement : DiskReplacement := by
  intro e z r hr sub pos C cp _ good
  obtain ⟨s,hs,sr⟩ := exists_between (half_lt_self hr)
  have sp := (half_pos hr).trans hs
  obtain ⟨g,off,reg⟩ :=
    regularize_circle_of_open_arc openArcSmoothing e sub pos sp sr cp good
  let a := g.toOpenPartialHomeomorph.trans e
  have src : closedBall z s ⊆ a.source :=
    (closedBall_subset_closedBall sr.le).trans (positive_precompose sub pos g off).1
  obtain ⟨f,out,fill⟩ := smooth_filling a sp src (fun x hx => reg x (Or.inl hx))
  refine ⟨f.trans g,?_,?_⟩
  · intro x hx
    have m : x ∉ ball z s :=
      fun h => hx (closedBall_subset_closedBall sr.le (ball_subset_closedBall h))
    change g (f x) = x
    rw [out x m,off x hx]
  · intro x hx
    by_cases h : x ∈ closedBall z s
    · exact fill x h
    · have hc := hx.resolve_left (fun y => h (closedBall_subset_closedBall hs.le y))
      apply (reg x (Or.inr hc)).congr
      filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem h] with y hy
      exact congrArg (⇑e ∘ ⇑g) (out y (fun k => hy (ball_subset_closedBall k)))

theorem annularOverlapSmoothing : AnnularOverlapSmoothing := by
  intro e z r hr sub pos C cp inc good _
  exact diskReplacement e z r hr sub pos C cp (fun _ h => (inc h).1) good

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- The marking class contains a positive C¹ diffeomorphism relative
to any finite marked set, without an Euler characteristic bound. -/
theorem relative_smoothing_finite_type (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g) :
    ∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P :=
  relative_smoothing_of_overlap M N fin ft annularOverlapSmoothing

/-- The same homeomorphism witnesses C¹ regularity in both directions,
a finite ring bound, and the specified relative marking. -/
theorem smooth_qc_finite_type (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g) :
    ∃ (v : M.X ≃ₜ N.X) (K : ℝ), PositiveC1 v ∧ PositiveC1 v.symm ∧
      RingQC K v ∧ IsOrientationPreservingMarking (M.f.trans v) ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P := by
  let : CompactSpace M.X := M.f.compactSpace
  obtain ⟨v,c,iso⟩ := relative_smoothing_finite_type M N fin ft
  obtain ⟨K,q⟩ := ringQC_of_positiveC1 c
  exact ⟨v,K,c,c.symm,q,Teichmuller.Hubbard.orientation_of_isotopic iso N.orientation,iso⟩

/-- In particular the family used to define the QC infimum is nonempty. -/
theorem initial_qc_finite_type (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g) :
    ∃ K : ℝ, RepresentsQC M N K := by
  obtain ⟨v,K,_,_,rep⟩ := smooth_qc_finite_type M N fin ft
  exact ⟨K,v,rep⟩

theorem minimum_solution_finite_type (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P) : ∃ a : MarkedSolution M N, a.Extremal := by
  have ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g :=
    neg.imp And.left (fun ⟨g,h,_⟩ => ⟨g,h⟩)
  obtain ⟨K,rep⟩ := initial_qc_finite_type M N fin ft
  exact minimum_solution_of_negative_finite_type fin neg rep

/-- The definition of the distance still uses the infimum.
For negative Euler characteristic, the infimum is attained. -/
theorem inf_is_min_finite_type (M N : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P) :
    IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) := by
  have ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g :=
    neg.imp And.left (fun ⟨g,h,_⟩ => ⟨g,h⟩)
  obtain ⟨K,rep⟩ := initial_qc_finite_type M N fin ft
  exact inf_is_min_of_negative_finite_type fin neg rep

open Quasiconformal.Tensor
variable {M N : MarkedRiemannSurface S P}

/-- The Gardiner criterion with the initial representative supplied.
The submersion and cotangent hypotheses remain explicit. -/
theorem existence_of_submersion_finite_type {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (fin : P.Finite) (neg : Negative S P)
    (D : Pairing (tensors M.X) Q) {F : tensors M.X → E}
    {L : tensors M.X →L[ℝ] E}
    (d : HasStrictFDerivAt F L 0) (onto : Surjective L)
    (ker : ∀ η : tensors M.X, D.eval η = 0 → L η = 0)
    (fiber : ∀ᶠ η in 𝓝 (0 : tensors M.X), F η = F 0 →
      ∃ R : MarkedRiemannSurface S P,
        Solves (asBall η) (M.f.symm.trans R.f) ∧ TeichEquivalent R M)
    (eq : CotangentEquality D) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  have ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g :=
    neg.imp And.left (fun ⟨g,h,_⟩ => ⟨g,h⟩)
  obtain ⟨u,c,iso⟩ := relative_smoothing_finite_type M N fin ft
  exact existence_of_smooth_submersion fin neg u c iso D d onto ker fiber eq

end Teichmuller.Gardiner
end
