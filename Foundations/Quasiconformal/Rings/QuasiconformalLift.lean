/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.CylinderUniformization
public import Foundations.RiemannSurfaces.Cylinders.HolomorphicLift

@[expose] public section
open RiemannSurface.Cylinders
/-! # Quasiconformal lifting from cylinder uniformization

Given T ∘ k = h ∘ R and a test annulus with map a, reparametrize
h ∘ (R ∘ a) on a new cylinder. Its continuous lift k ∘ a is then
holomorphic in the new parameter, even at the branch points of T.
Equivariance in the strip preserves the exact period of the test.
-/
open Thurston Set Function Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Surface.FiniteType

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X']

/-- Lift the K-quasiconformal annulus bound through a holomorphic
square between arbitrary Riemann surfaces. Only the map T must have
finite fibers. This proof needs no assumption on its branch set. -/
theorem qc_lift {Y Y' : Type}
    [T2Space X'] [ChartedSpace ℂ X'] [IsManifold 𝓘(ℂ) ω X']
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Y'] [T2Space Y'] [SecondCountableTopology Y']
    [ChartedSpace ℂ Y'] [IsManifold 𝓘(ℂ) ω Y']
    {R : X → Y} {T : X' → Y'}
    (r : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (t : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T)
    (ft : ∀ y, (T ⁻¹' {y}).Finite) {K : ℝ} (gt : 1 < K)
    (h : Y ≃ₜ Y') (k : X ≃ₜ X') (qc : RingQC K h)
    (comm : ∀ z, T (k z) = h (R z)) : RingQC K k := by
  refine ⟨qc.1,?_⟩
  intro A
  obtain ⟨u,du,im,emb⟩ := unit_param A
  have pos : 0 < A.modulus := div_pos A.hpos A.cpos
  have per (z : ℂ) (hz : z ∈ strip A.modulus) : u (z + 1) = u z :=
    (emb _ (by simpa [strip] using hz) z hz).mpr ⟨1,by simp⟩
  obtain ⟨L,p,lo,hi,φ,c,b,step,hol⟩ := uniformize gt h qc pos (R ∘ u)
    (r.comp_mdifferentiableOn du) (fun z hz => congrArg R (per z hz))
  let v := k ∘ u ∘ φ
  have cv : ContinuousOn v (strip L) :=
    k.continuous.comp_continuousOn (du.continuousOn.comp c b.mapsTo)
  have eq : T ∘ v = h ∘ (R ∘ u) ∘ φ := funext fun _ => comm _
  have dv := lift_on_open t ft (isOpen_lt Complex.continuous_im.abs continuous_const)
    cv (eq.symm ▸ hol)
  let B : Cylinder (∅ : Set X') := ⟨L,1,p,one_pos,v,dv,fun _ _ => notMem_empty _,
    deck_relation emb k b step⟩
  have bm : B.modulus = L := div_one _
  refine ⟨B,?_,?_⟩
  · change (k ∘ u ∘ φ) '' strip L = k '' A.region
    rw [image_comp,image_comp,b.image_eq,im]
  · rw [bm, div_le_iff₀' (zero_lt_one.trans_le qc.1)]
    exact ⟨lo,hi⟩

end Surface.FiniteType
end
