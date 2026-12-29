/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Distortion

@[expose] public section
open Surface Surface.FiniteType
/-! # The annular distortion condition in a planar patch

Embedding an annulus in a surface by a holomorphic coordinate, and
expressing its image in a target chart, preserve the period and height
of the respective cylinders.
-/
open Set
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Rings

/-- A planar ring condition tested on annuli contained in the patch. -/
def RingOn (K : ℝ) (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  1 ≤ K ∧ ∀ A : Cylinder (∅ : Set ℂ), A.region ⊆ D →
    ∃ B : Cylinder (∅ : Set ℂ), B.region = f '' A.region ∧
      A.modulus / K ≤ B.modulus ∧ B.modulus ≤ K * A.modulus

theorem patch_cylinder {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] {D : Set X} {p : X → Z}
    (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) (inj : InjOn p D)
    (A : Cylinder (∅ : Set X)) (inc : A.region ⊆ D) :
    ∃ B : Cylinder (∅ : Set Z), B.region = p '' A.region ∧ B.modulus = A.modulus := by
  have maps : MapsTo A.g (strip A.h) D := fun _ hz => inc ⟨_,hz,rfl⟩
  let B : Cylinder (∅ : Set Z) := {
    h := A.h
    c := A.c
    hpos := A.hpos
    cpos := A.cpos
    g := p ∘ A.g
    hol := h.comp A.hol maps
    avoids := fun _ _ => notMem_empty _
    embedded := fun z hz w hw =>
      (inj.eq_iff (maps hz) (maps hw)).trans (A.embedded z hz w hw) }
  exact ⟨B,(image_image p A.g (strip A.h)).symm,rfl⟩

/-- Restrict ring quasiconformality to an injective holomorphic parameter
and a target chart. The distortion bound does not change. -/
theorem _root_.Surface.FiniteType.RingQC.patch {X Z : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {K : ℝ} {u : X ≃ₜ Z} (q : RingQC K u) {D : Set ℂ} {p : ℂ → X}
    (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) (inj : InjOn p D) (b : Z)
    (range : ∀ z ∈ D, u (p z) ∈ (chartAt ℂ b).source) :
    RingOn K D (chartAt ℂ b ∘ u ∘ p) ∧ ContinuousOn (chartAt ℂ b ∘ u ∘ p) D ∧
      InjOn (chartAt ℂ b ∘ u ∘ p) D := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  let c := chartAt ℂ b
  have maps : MapsTo (u ∘ p) D c.source := fun _ hz => range _ hz
  refine ⟨⟨q.1,?_⟩,c.continuousOn.comp (u.continuous.comp_continuousOn h.continuousOn) maps,
    c.injOn.comp (u.injective.comp_injOn inj) maps⟩
  intro A sub
  obtain ⟨B,rb,mb⟩ := patch_cylinder h inj A sub
  obtain ⟨C,rc,lo,hi⟩ := q.2 B
  have inc : C.region ⊆ c.source := by
    rw [rc,rb,image_image]
    exact (maps.mono_left sub).image_subset
  obtain ⟨D',rd,md⟩ := patch_cylinder (mdifferentiable_chart (I := 𝓘(ℂ)) b).1 c.injOn C inc
  rw [mb] at lo hi
  refine ⟨D',?_,md.symm ▸ lo,md.symm ▸ hi⟩
  rw [rd,rc,rb,image_image,image_image]
  rfl

end Quasiconformal.Rings
end
