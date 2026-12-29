/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SurfaceSharpLimit
public import Foundations.TeichmullerSpaces.Gardiner.Existence
public import Foundations.TeichmullerSpaces.Hubbard.IsotopyOrientation

@[expose] public section
open Set Filter Topology Surface Surface.FiniteType Teichmuller.Extremal
noncomputable section
namespace Surface.Isotopy

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z] {P : Set S}

/-- The exact local-topological input needed for closure of relative
isotopy classes. This is a proposition, not an axiom: it remains to
construct the neighborhood on arbitrary finite-type surfaces. -/
def IdentityIsotopyNeighborhood (S : Type) [TopologicalSpace S] (P : Set S) : Prop :=
  ∃ U : Set C(S,S), U ∈ 𝓝 (Homeomorph.refl S).toContinuousMap ∧
    ∀ u : S ≃ₜ S, u.toContinuousMap ∈ U → (∀ x ∈ P, u x = x) →
      SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl S).toContinuousMap P

/-- Reduction to a neighborhood of the identity. Only forward
compact-open convergence is needed for this step, since the limit
is already a homeomorphism. -/
theorem relative_isotopy_limit_of_identity_neighborhood
    (H : IdentityIsotopyNeighborhood S P) (a : ℕ → S ≃ₜ Z) (h r : S ≃ₜ Z)
    (iso : ∀ n, SurfaceIsotopicRel (a n).toContinuousMap r.toContinuousMap P)
    (lim : Tendsto (fun n => (a n).toContinuousMap) atTop (𝓝 h.toContinuousMap))
    (marks : ∀ x ∈ P, h x = r x) :
    SurfaceIsotopicRel h.toContinuousMap r.toContinuousMap P := by
  obtain ⟨U,hU,hlocal⟩ := H
  let u (n : ℕ) := (a n).trans h.symm
  have eu (n : ℕ) : (u n).toContinuousMap = h.symm.toContinuousMap.comp (a n).toContinuousMap := by
    ext x; rfl
  have e : h.symm.toContinuousMap.comp h.toContinuousMap = (Homeomorph.refl S).toContinuousMap := by
    ext x; exact h.symm_apply_apply x
  have lu := (ContinuousMap.continuous_postcomp h.symm.toContinuousMap).continuousAt.tendsto.comp lim
  rw [e] at lu
  have ev : ∀ᶠ n in atTop, (u n).toContinuousMap ∈ U :=
    (lu.eventually hU).mono (fun n hn => (eu n).symm ▸ hn)
  obtain ⟨n,hn⟩ := ev.exists
  have fix : ∀ x ∈ P, u n x = x := by
    intro x hx
    obtain ⟨A,hA⟩ := iso n
    change h.symm (a n x) = x
    rw [show a n x = r x from (A.eq_fst 1 hx).symm.trans (A.eq_snd 1 hx),← marks x hx,h.symm_apply_apply]
  have path := (hlocal (u n) hn fix).postcomp h
  have l : h.toContinuousMap.comp (u n).toContinuousMap = (a n).toContinuousMap := by
    ext x; exact h.apply_symm_apply (a n x)
  have rr : h.toContinuousMap.comp (Homeomorph.refl S).toContinuousMap = h.toContinuousMap := by
    ext x; rfl
  rw [l,rr] at path
  obtain ⟨A,hA⟩ := path
  exact (show SurfaceIsotopicRel h.toContinuousMap (a n).toContinuousMap P from
    ⟨A.symm,fun t => hA (unitInterval.symm t)⟩).trans (iso n)

end Surface.Isotopy

namespace Teichmuller.Gardiner
open Surface.Isotopy Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

/-- The entire marked-limit property in Gardiner's Ascoli step
now follows from the single relative-isotopy neighborhood input.
Orientation follows from the recovered isotopy. -/
theorem stable_limits_of_identity_neighborhood (H : IdentityIsotopyNeighborhood S P)
    (K : ℝ) : StableRepresentativeLimits M N K := by
  intro a g seq lim inv marks
  have iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P := by
    apply relative_isotopy_limit_of_identity_neighborhood H (fun n => M.f.trans (a n))
      (M.f.trans g) N.f (fun n => (seq n).2.2) _ marks
    exact (ContinuousMap.continuous_precomp M.f.toContinuousMap).continuousAt.tendsto.comp lim
  have pos := Teichmuller.Hubbard.orientation_of_isotopic iso N.orientation
  exact ⟨ring_sharp_limit M.f M.orientation (seq 0).1.1 (fun n => (seq n).1)
    (fun n => (seq n).2.1) lim pos,pos,iso⟩

/-- With the independent equicontinuity inputs, local relative
isotopy around the identity suffices for actual attainment of the
geometric infimum. No analytic limit property remains a hypothesis. -/
theorem minimum_solution_of_identity_neighborhood [CompactSpace S] (H : IdentityIsotopyNeighborhood S P)
    {K₀ : ℝ} (ex : RepresentsQC M N K₀) (eq : EquiRepresentatives M N K₀)
    (rev : EquiRepresentatives N M K₀) : ∃ a : MarkedSolution M N, a.Extremal :=
  minimum_solution_of_stable_limits ex eq rev (fun K _ => stable_limits_of_identity_neighborhood H K)

end Teichmuller.Gardiner
end
