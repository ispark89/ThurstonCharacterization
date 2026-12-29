/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.TorusFill
public import TeichmullerSpace.Forget
@[expose] public section
open Set Function Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
/-- A finite genus witness or an explicit sphere model for the compactification. -/
def Surface.HasFiniteType (S : Type) [TopologicalSpace S] : Prop :=
  Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g

theorem Surface.FiniteType.Negative.hasFiniteType {S : Type} [TopologicalSpace S] {P : Set S}
    (h : Negative S P) : Surface.HasFiniteType S := by
  rcases h with ⟨s,_⟩ | ⟨g,w,_⟩
  · exact .inl s
  exact .inr ⟨g,w⟩

namespace Teichmuller
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- Add the label under the origin of the plane cover, then fill it in the
unit-area differential. The same map and the same tensor work after forgetting. -/
theorem Gardiner.existence_torus (gen : HasTopologicalGenus S 1)
    (M N : MarkedRiemannSurface S ∅) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  let := M.f.compactSpace
  have par : Parabolic S ∅ := Or.inr ⟨1,gen,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨A,hol,p,cov,onto,dp⟩ := External.parabolic_uniformization finite_empty par (M.remark ∅)
  let e : A.X ≃ₜ M.X :=
    (A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))).trans M.f
  have de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := hol
  let T := e ∘ p
  let x := M.f.symm (T 0)
  obtain ⟨K,h,pos,iso,qc,inv,dir⟩ := Gardiner.existence_of_genus (finite_singleton x) gen
    (fun _ => singleton_nonempty _) (M.remark {x}) (N.remark {x})
  refine ⟨K,h,pos,iso.mono (empty_subset _),qc,inv,?_⟩
  rcases dir with conf | ⟨gt,q,μ,area,tensor,sol⟩
  · exact .inl conf
  have eq : (M.remark {x}).f '' {x} = {T 0} := by
    change M.f '' {M.f.symm (T 0)} = _
    rw [image_singleton,M.f.apply_symm_apply]
    rfl
  have res : ∃ Q : QuadraticDifferential (M.f '' (∅ : Set S)), Q.area univ = 1 ∧
      Quasiconformal.Tensor.TensorOf Q ((K-1)/(K+1)) μ := by
    rw [image_empty]
    change QuadraticDifferential ((M.remark {x}).f '' {x}) at q
    revert tensor area q
    rw [eq]
    intro q area tensor
    obtain ⟨Q,a,t⟩ := Gardiner.Torus.fill (cov.homeomorph_comp e) (e.surjective.comp onto) (de.comp dp) q
    exact ⟨Q,a.trans area,t _ _ tensor⟩
  obtain ⟨Q,a,t⟩ := res
  exact .inr ⟨gt,Q,μ,a,t,sol⟩

/-- Teichmüller existence for a compact marked surface of specified genus. -/
theorem teichmuller_existence (fin : P.Finite) {g : ℕ} (gen : HasTopologicalGenus S g)
    (M N : MarkedRiemannSurface S P) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  by_cases h : g = 1 → P.Nonempty
  · exact Gardiner.existence_of_genus fin gen h M N
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  exact Gardiner.existence_torus gen M N

theorem teichmuller_existence_finite_type (fin : P.Finite)
    (ft : Surface.HasFiniteType S)
    (M N : MarkedRiemannSurface S P) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  rcases ft with sph | ⟨g,gen⟩
  · exact Gardiner.existence_sphere fin (.inl sph) M N
  exact teichmuller_existence fin gen M N

end Teichmuller
end
