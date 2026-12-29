/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.NegativeExistence
public import TeichmullerSpace.NormalForm
public import Foundations.Quasiconformal.Tensor.SphereBase
@[expose] public section
open Surface Surface.FiniteType Thurston Thurston.Sphere Set Filter Topology
open Quasiconformal.Tensor Surface.Isotopy Surface.Beltrami
open scoped Manifold ContDiff Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] {P : Set S}

theorem normalized_path (b : S ≃ₜ Y) (P : Set S)
    (fix : ∀ μ : Disk, ∀ x ∈ P, (solution μ).val (b x) = b x) (ν : Disk) :
    SurfaceIsotopicRel b.toContinuousMap (b.trans (solution ν).val).toContinuousMap P := by
  let c (t : unitInterval) : Coeff := t.val • ν.val
  have small (t : unitInterval) : ‖c t‖ < 1 := by
    unfold c
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt
      (mem_ball_zero_iff.mp ν.property)
  let v (t : unitInterval) : Disk := ⟨c t,mem_ball_zero_iff.mpr (small t)⟩
  refine ⟨{ toFun := fun p => (solutionMap (c p.1)).val (b p.2)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := fun t x hx => fix (v t) x hx },
          fun t => (b.trans (solution (v t)).val).isHomeomorph⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    exact (Quasiconformal.AhlforsBers.normalizedSolution_joint_continuous
      (c p.1) (small p.1) (b p.2)).comp (f := fun q : unitInterval × S =>
        (c q.1,b q.2)) (by unfold c; fun_prop)
  · intro x
    change (solutionMap (c 0)).val (b x) = b x
    rw [show c 0 = 0 by simp [c],Quasiconformal.AhlforsBers.zero_solution_map]
    rfl
  · intro x
    change (solutionMap (c 1)).val (b x) = (solutionMap ν.val).val (b x)
    rw [show c 1 = ν.val by simp [c]]

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
  [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

theorem existence_sphere (fin : P.Finite)
    (sph : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0)
    (M N : MarkedRiemannSurface S P) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  by_cases le : P.ncard ≤ 3
  case neg =>
    apply existence_negative fin _ M N
    exact sph.imp (fun e => ⟨e,by omega⟩) (fun g => ⟨0,g,by unfold IsHyperbolicType; omega⟩)
  obtain ⟨a₀,d₀,i₀⟩ := (Surface.External.spherical_uniformization finite_empty
    (M.remark ∅)) ⟨rfl,sph⟩
  change M.X ≃ₜ Y at a₀
  let f := M.f.trans a₀
  have size : (f '' P).ncard ≤ 3 := by rw [ncard_image_of_injective P f.injective]; exact le
  obtain ⟨T,_,sub,c⟩ := Set.exists_superset_ncard_eq (fin.image f) size
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Set.ncard_eq_three.mp c
  obtain ⟨t,dt,tx,ty,tz⟩ := Thurston.Sphere.normalize xy xz yz
  let a := a₀.trans t
  have da : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a := dt.comp d₀
  have ia : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a.symm := i₀.comp (inverse_holomorphic dt)
  let b := M.f.trans a
  have pos : PositiveMarking b := positive_of_biholomorph M a da ia
  have fix (μ : Disk) (p : S) (hp : p ∈ P) : (solution μ).val (b p) = b p := by
    have q := sub (mem_image_of_mem f hp)
    change (solution μ).val (t (f p)) = t (f p)
    rcases q with e|e|e
    · rw [show f p = x from e,tx]; exact (normalized μ).2.2
    · rw [show f p = y from e,ty]; exact (normalized μ).1
    · rw [show f p = z from e,tz]; exact (normalized μ).2.1
  obtain ⟨K,u,q,orient,iso⟩ := initial_qc_sphere (pos.marked P) N fin sph
  change Y ≃ₜ N.X at u
  let : IsManifold 𝓘(ℂ) ω Y := (pos.marked P).analytic
  obtain ⟨μ,_,sol⟩ := fixed_tensor_sharp b pos.oriented u orient q
  let ν := affineDisk μ
  let w := (solution ν).val
  have sw : Quasiconformal.Tensor.Solves μ w := solves_of_affine (solves ν)
  let h := w.symm.trans u
  have dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := transition sol sw
  have ih : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm := transition sw sol
  have path := (normalized_path b P fix ν).postcomp h
  have eq : h.toContinuousMap.comp (b.trans w).toContinuousMap = (b.trans u).toContinuousMap := by
    ext p
    exact congrArg u (w.symm_apply_apply (b p))
  rw [eq] at path
  have rel : SurfaceIsotopicRel (M.f.trans (a.trans h)).toContinuousMap N.f.toContinuousMap P :=
    path.trans iso
  exact ⟨1,a.trans h,Teichmuller.Hubbard.orientation_of_isotopic rel N.orientation,rel,
    holomorphic_ring_one (dh.comp da),holomorphic_ring_one (ia.comp ih),
    Or.inl ⟨rfl,dh.comp da,ia.comp ih⟩⟩

/-- A genus witness suffices, except for the closed torus without marks. -/
theorem existence_of_genus (fin : P.Finite) {g : ℕ} (gen : HasTopologicalGenus S g)
    (marked : g = 1 → P.Nonempty) (M N : MarkedRiemannSurface S P) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  by_cases z : g = 0
  · subst g
    exact existence_sphere fin (.inr gen) M N
  refine existence_negative fin (.inr ⟨g,gen,?_⟩) M N
  unfold IsHyperbolicType
  by_cases one : g = 1
  · have := (Set.ncard_pos fin).mpr (marked one)
    omega
  omega

end Teichmuller.Gardiner
end
