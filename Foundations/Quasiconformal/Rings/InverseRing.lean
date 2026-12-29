/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.InverseWeakBound
public import Foundations.Quasiconformal.Rings.InversePatch
public import Foundations.Quasiconformal.Rings.ModulusUnique
public import Foundations.Quasiconformal.Weyl.SurfaceSobolev
public import Foundations.Quasiconformal.Rings.InverseMarking

@[expose] public section
open Quasiconformal.Rings
/-! # Sharp inverse distortion from the forward ring condition

The plane argument constructs the inverse weak derivatives by transporting
the adjugate identity with the Jacobian measure. This supplies some finite
ring constant for the inverse. Uniqueness of annular modulus then recovers
the precise forward constant. No inverse distortion input is needed.
-/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open Beltrami Weyl

namespace FiniteType
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Z] {g : X ≃ₜ Z} {K : ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

theorem RingQC.inverse_sobolev (q : RingQC K g)
    (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) : SurfaceSobolevQC g.symm := by
  obtain ⟨k,kn,lt,bd⟩ := uniform_dilatation q.1
  refine ⟨k,kn,lt,?_⟩
  intro D op _ p dp ip
  refine ⟨false,?_⟩
  intro x
  obtain ⟨U,u,ou,cu,iu,r,im,inv,nn⟩ := inverse_patch q op dp ip x b pos orient
  have a := r.admissible ou cu iu
  have c := g.symm.continuous.comp_continuousOn dp.continuousOn
  have cf : ContinuousOn (chartAt ℂ x ∘ g.symm ∘ p) (u '' U) := by
    rw [im]
    exact (chartAt ℂ x).continuousOn.comp (c.mono inter_subset_left) (fun _ h => h.2)
  rw [← im]
  refine inverse_weak_bound ou a iu (fun o h => r.open_image ou o h) cf inv nn kn lt ?_
  filter_upwards [a.2.1,nn] with z d n hz
  exact bd r ou cu iu z hz (d hz) (n hz)

/-- The same constant works on the inverse. Only the forward ring
condition and the positive marking are hypotheses. -/
theorem RingQC.inverse (q : RingQC K g)
    (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) : RingQC K g.symm := by
  obtain ⟨_,r⟩ := (q.inverse_sobolev b pos orient).ring
  refine ⟨q.1,?_⟩
  intro A
  obtain ⟨B,e,_,_⟩ := r.2 A
  obtain ⟨C,h,lo,hi⟩ := q.2 B
  have eq : C.region = A.region := by
    rw [h,e,image_image]
    simp
  have m := cylinder_modulus_unique C A eq
  rw [m] at lo hi
  have kp := zero_lt_one.trans_le q.1
  exact ⟨B,e,(div_le_iff₀' kp).mpr hi,(div_le_iff₀' kp).mp lo⟩

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.analytic

/-- The inverse of the given representative realizes the reverse marking. -/
theorem RepresentsQC.symm (h : RepresentsQC M N K) : RepresentsQC N M K := by
  obtain ⟨g,q,orient,iso⟩ := h
  exact ⟨g.symm,q.inverse M.f M.orientation orient,inverse_marking M N g orient iso⟩

theorem representsQC_comm : RepresentsQC M N K ↔ RepresentsQC N M K :=
  ⟨RepresentsQC.symm,RepresentsQC.symm⟩

end FiniteType
end Surface
end
