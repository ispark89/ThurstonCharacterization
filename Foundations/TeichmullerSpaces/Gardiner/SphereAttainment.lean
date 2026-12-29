/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SphereCompactness
public import Mathlib.Topology.Order.IsLUB

@[expose] public section
/-! # Exact remaining inputs for marked attainment on the sphere

The coefficient minimization now needs only the two stability properties
of limits of homeomorphisms: sharp distortion and relative isotopy.
A minimizing subsequence, a normalized homeomorphic limit, and recovery
of the given point images are theorems. The two stability propositions
below are not axioms. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology Metric
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Beltrami Surface.SphereQuadratic

def SphereMarkedFiber (P : Set Y) (ref : Disk) : Set Disk :=
  {μ | SurfaceIsotopicRel (solution μ).val.toContinuousMap (solution ref).val.toContinuousMap P}

theorem sphereMarkedFiber_self (P : Set Y) (ref : Disk) :
    ref ∈ SphereMarkedFiber P ref :=
  ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => (solution ref).val.isHomeomorph⟩

/-- The remaining sharp analytical limit property. No a.e. convergence
of coefficients is required of the input sequence. -/
def SphereSharpLimits : Prop :=
  ∀ (a : ℕ → Disk) (g : Y ≃ₜ Y) (r : ℝ), 0 ≤ r → r < 1 → Normalized g →
    Tendsto (fun n => ‖(a n).val‖) atTop (𝓝 r) →
    Tendsto (fun n => (solution (a n)).val.toContinuousMap) atTop (𝓝 g.toContinuousMap) →
    Tendsto (fun n => (solution (a n)).val.symm.toContinuousMap) atTop (𝓝 g.symm.toContinuousMap) →
    ∃ μ : Disk, ‖μ.val‖ ≤ r ∧ (solution μ).val = g

/-- The remaining topological limit property. The limit is already
a normalized homeomorphism with the correct images of the marks. -/
def SphereMarkedLimits (P : Set Y) (ref : Disk) : Prop :=
  ∀ (a : ℕ → Disk) (g : Y ≃ₜ Y), (∀ n, a n ∈ SphereMarkedFiber P ref) →
    Normalized g → (∀ x ∈ P, g x = (solution ref).val x) →
    Tendsto (fun n => (solution (a n)).val.toContinuousMap) atTop (𝓝 g.toContinuousMap) →
    Tendsto (fun n => (solution (a n)).val.symm.toContinuousMap) atTop (𝓝 g.symm.toContinuousMap) →
    SurfaceIsotopicRel g.toContinuousMap (solution ref).val.toContinuousMap P

/-- Point images are automatically preserved in compact-open limits.
This does not assert the stronger relative isotopy statement. -/
theorem sphere_limit_mark_values {P : Set Y} {ref : Disk} {a : ℕ → Disk}
    {g : Y ≃ₜ Y} (ha : ∀ n, a n ∈ SphereMarkedFiber P ref)
    (lim : Tendsto (fun n => (solution (a n)).val.toContinuousMap) atTop (𝓝 g.toContinuousMap)) :
    ∀ x ∈ P, g x = (solution ref).val x := by
  intro x hx
  have h (n : ℕ) : (solution (a n)).val x = (solution ref).val x := by
    obtain ⟨H,_⟩ := ha n
    exact (H.eq_fst 1 hx).symm.trans (H.apply_one x)
  exact tendsto_nhds_unique (((continuous_id (X := C(Y,Y))).eval_const x).continuousAt.tendsto.comp lim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n).symm))

/-- There is a coefficient minimizing sequence in the marked fiber
whose norms never exceed the norm of the original representative, and
whose solutions and inverses converge to a normalized homeomorphism. -/
theorem sphere_minimizing_subseq (P : Set Y) (ref : Disk) :
    ∃ (a : ℕ → Disk) (g : Y ≃ₜ Y) (r : ℝ),
      0 ≤ r ∧ r < 1 ∧ Normalized g ∧
      (∀ n, a n ∈ SphereMarkedFiber P ref) ∧
      (∀ n, ‖(a n).val‖ ≤ ‖ref.val‖) ∧
      Tendsto (fun n => ‖(a n).val‖) atTop (𝓝 r) ∧
      (∀ μ ∈ SphereMarkedFiber P ref, r ≤ ‖μ.val‖) ∧
      Tendsto (fun n => (solution (a n)).val.toContinuousMap) atTop (𝓝 g.toContinuousMap) ∧
      Tendsto (fun n => (solution (a n)).val.symm.toContinuousMap) atTop (𝓝 g.symm.toContinuousMap) := by
  let A := {r : ℝ | ∃ μ ∈ SphereMarkedFiber P ref, ‖μ.val‖ ≤ ‖ref.val‖ ∧ r = ‖μ.val‖}
  have ne : A.Nonempty := ⟨‖ref.val‖,ref,sphereMarkedFiber_self P ref,le_rfl,rfl⟩
  have lo : ∀ x ∈ A, 0 ≤ x := by
    rintro x ⟨μ,_,_,rfl⟩
    exact norm_nonneg _
  have lb : BddBelow A := ⟨0,lo⟩
  have kn : 0 ≤ sInf A := le_csInf ne lo
  have less : sInf A ≤ ‖ref.val‖ := csInf_le lb ⟨ref,sphereMarkedFiber_self P ref,le_rfl,rfl⟩
  have kl : ‖ref.val‖ < 1 := mem_ball_zero_iff.mp ref.property
  obtain ⟨u,_,lim,mem⟩ := exists_seq_tendsto_sInf ne lb
  choose a ha hbound e using mem
  obtain ⟨g,s,hs,ng,lf,li⟩ := normalizedSolution_subseq_homeomorph (norm_nonneg _) kl a hbound
  have normlim : Tendsto (fun n => ‖(a n).val‖) atTop (𝓝 (sInf A)) := lim.congr e
  refine ⟨a ∘ s,g,sInf A,kn,less.trans_lt kl,ng,fun n => ha (s n),fun n => hbound (s n),
    normlim.comp hs.tendsto_atTop,?_,lf,li⟩
  intro μ hμ
  by_cases hm : ‖μ.val‖ ≤ ‖ref.val‖
  · exact csInf_le lb ⟨μ,hμ,hm,rfl⟩
  · exact less.trans (le_of_lt (lt_of_not_ge hm))

/-- Given just the sharp and marked limit properties, the infimum
of the coefficient norm in the full marked fiber is attained. -/
theorem sphere_attainment_of_stable_limits (P : Set Y) (ref : Disk)
    (sharp : SphereSharpLimits) (marked : SphereMarkedLimits P ref) :
    ∃ μ ∈ SphereMarkedFiber P ref,
      IsLeast {r : ℝ | ∃ ω ∈ SphereMarkedFiber P ref, r = ‖ω.val‖} ‖μ.val‖ ∧
      SphereMarkedMinimum P μ := by
  obtain ⟨a,g,r,rn,rl,ng,ha,_,nl,lower,lf,li⟩ := sphere_minimizing_subseq P ref
  obtain ⟨μ,hμ,eq⟩ := sharp a g r rn rl ng nl lf li
  have iso : μ ∈ SphereMarkedFiber P ref := by
    change SurfaceIsotopicRel (solution μ).val.toContinuousMap (solution ref).val.toContinuousMap P
    rw [eq]
    exact marked a g ha ng (sphere_limit_mark_values ha lf) lf li
  refine ⟨μ,iso,⟨⟨μ,iso,rfl⟩,?_⟩,?_⟩
  · rintro x ⟨ω,hω,rfl⟩
    exact hμ.trans (lower ω hω)
  · intro ω hw
    exact hμ.trans (lower ω (hw.trans iso))

/-- Gardiner's punctured-sphere existence argument now has only
the two homeomorphic limit properties as explicit inputs. -/
theorem sphere_existence_of_stable_limits {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (ref : Disk) (sharp : SphereSharpLimits) (marked : SphereMarkedLimits P ref) :
    ∃ μ ∈ SphereMarkedFiber P ref, SphereMarkedMinimum P μ ∧
      (μ.val = 0 ∨ ∃ q : Q P, dhNorm q = 1 ∧
        ∀ᵐ z : ℂ, μ.val z = (‖μ.val‖:ℂ) * phase (coeff q z)) := by
  obtain ⟨μ,iso,_,opt⟩ := sphere_attainment_of_stable_limits P ref sharp marked
  exact ⟨μ,iso,opt,sphere_marked_minimum_dichotomy hp hi h0 h1 μ opt⟩

/-- The admissible ring dilatations of normalized maps in a specified
relative marking class. This definition does not invoke a metric or
assume that the infimum is attained. -/
def SphereMarkedDilatations (P : Set Y) (ref : Disk) : Set ℝ :=
  {K | ∃ g : Y ≃ₜ Y, Normalized g ∧ SphereQuadratic.RingQC K g ∧
    SurfaceIsotopicRel g.toContinuousMap (solution ref).val.toContinuousMap P}

/-- A coefficient minimum realizes the least ring dilatation among
ALL normalized ring-QC representatives, not just a subclass of them.
The MRMT optimality statement converts the algebraic norms to the
actual optimal ring constants. -/
theorem sphere_dilatation_isLeast_of_minimum {P : Set Y} {ref μ : Disk}
    (iso : μ ∈ SphereMarkedFiber P ref) (opt : SphereMarkedMinimum P μ) :
    IsLeast (SphereMarkedDilatations P ref) ((1+‖μ.val‖)/(1-‖μ.val‖)) := by
  refine ⟨⟨(solution μ).val,normalized μ,(solution_dilatation μ).1,iso⟩,?_⟩
  rintro K ⟨g,ng,qg,ig⟩
  obtain ⟨l,_,_,H⟩ := uniform_parameters qg.1
  obtain ⟨ν,_,e⟩ := H g ng qg
  have iν : SurfaceIsotopicRel (solution ν).val.toContinuousMap
      (solution μ).val.toContinuousMap P := by
    rw [← e]
    obtain ⟨S,hS⟩ := iso
    exact ig.trans ⟨S.symm,fun t => hS (unitInterval.symm t)⟩
  have h := opt ν iν
  have d : K ∈ {K : ℝ | SphereQuadratic.RingQC K (solution ν).val} := by
    rw [← e]
    exact qg
  apply le_trans _ ((solution_dilatation ν).2 d)
  exact (div_le_div_iff₀ (sub_pos.mpr (mem_ball_zero_iff.mp μ.property))
    (sub_pos.mpr (mem_ball_zero_iff.mp ν.property))).mpr (by nlinarith)

theorem sphere_dilatation_inf_eq_of_minimum {P : Set Y} {ref μ : Disk}
    (iso : μ ∈ SphereMarkedFiber P ref) (opt : SphereMarkedMinimum P μ) :
    sInf (SphereMarkedDilatations P ref) = (1+‖μ.val‖)/(1-‖μ.val‖) :=
  (sphere_dilatation_isLeast_of_minimum iso opt).csInf_eq

end Teichmuller.Gardiner
end
