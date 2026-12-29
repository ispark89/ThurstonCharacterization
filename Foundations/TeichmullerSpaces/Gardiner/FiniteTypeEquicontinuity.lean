/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PlaneCoverEquicontinuity
public import Foundations.TeichmullerSpaces.Gardiner.SphereEquicontinuity

@[expose] public section
open Set Surface Surface.FiniteType Surface.Isotopy Teichmuller.Extremal
noncomputable section
namespace Teichmuller.Gardiner
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P} {K : ℝ}

/-- All negative finite-type marked surfaces have equicontinuous
representative sublevels. Genus zero uses three fixed labels; genus one
uses the bounded area of the injective lift to the flat cover; higher
genus uses the bounded disk cover. -/
theorem equiRepresentatives_of_negative (fin : P.Finite) (neg : Negative S P)
    (one : 1 ≤ K) : EquiRepresentatives M N K := by
  have sphere (sph : Spherical S ∅) (three : 3 ≤ P.ncard) :
      EquiRepresentatives M N K := by
    apply equiRepresentatives_of_spherical sph _ one
    obtain ⟨p,hp,x,hx,y,hy,px,py,xy⟩ := (two_lt_ncard fin).mp (by omega : 2 < P.ncard)
    exact ⟨p,hp,x,hx,y,hy,px,py,xy⟩
  rcases neg with ⟨sph,three⟩|⟨g,genus,hyp⟩
  · exact sphere ⟨rfl,Or.inl sph⟩ three
  unfold IsHyperbolicType at hyp
  rcases g with _|(_|g)
  · exact sphere ⟨rfl,Or.inr genus⟩ (by omega)
  · exact equiRepresentatives_of_genus_one genus one
  · exact equiRepresentatives_of_negative_closed
      (Or.inr ⟨g+2,genus,by unfold IsHyperbolicType; omega⟩) one

/-- For all negative finite-type marked surfaces the only remaining
compactness input for attainment is the relative isotopy neighborhood. -/
theorem minimum_solution_of_negative (fin : P.Finite) (neg : Negative S P)
    (H : IdentityIsotopyNeighborhood S P) (ex : RepresentsQC M N K) :
    ∃ a : MarkedSolution M N, a.Extremal := by
  have one : 1 ≤ K := by
    obtain ⟨g,q,_,_⟩ := ex
    exact q.1
  exact minimum_solution_of_identity_neighborhood H ex
    (equiRepresentatives_of_negative fin neg one)
    (equiRepresentatives_of_negative fin neg one)

end Teichmuller.Gardiner
end
