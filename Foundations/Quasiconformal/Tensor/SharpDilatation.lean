/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.StripParam
public import Foundations.RiemannSurfaces.Cylinders.StripHeights

@[expose] public section
open RiemannSurface.Cylinders Surface Surface.FiniteType
/-! # Sharp geometric distortion of a solution of the Beltrami equation -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Z] {μ : Ball X} {g : X ≃ₜ Z}

/-- Qualitative QC provides a cylinder coordinate. The quantitative
conclusions of cylinder uniformization are discarded. The energy
estimates supply the sharp constant, even for k = 0. -/
theorem PatchBound.ring {k : ℝ} (bd : PatchBound k g)
    (qual : ∃ K, RingQC K g) (kn : 0 ≤ k) (kl : k < 1) : RingQC ((1+k)/(1-k)) g := by
  have le : 1 ≤ (1+k)/(1-k) := by rw [le_div_iff₀ (by linarith : 0 < 1-k)]; linarith
  refine ⟨le,?_⟩
  intro A
  obtain ⟨u,du,im,emb⟩ := unit_param A
  have pos : 0 < A.modulus := div_pos A.hpos A.cpos
  have per (z : ℂ) (hz : z ∈ strip A.modulus) : u (z + 1) = u z :=
    (emb _ (by simpa [strip] using hz) z hz).mpr ⟨1,by simp⟩
  obtain ⟨J,q⟩ := qual
  obtain ⟨L,p,_,_,φ,c,b,step,hol⟩ :=
    uniformize (K := J+1) (by linarith [q.1]) g (q.mono (by linarith)) pos u du per
  let f := Function.invFunOn φ (strip L)
  have inv : InvOn f φ (strip L) (strip A.modulus) := b.invOn_invFunOn
  have bf := b.symm inv.symm
  have sf : ∀ z ∈ strip A.modulus, f (z + 1) = f z + 1 := by
    intro z hz
    have hz' : z + 1 ∈ strip A.modulus := by simpa [strip] using hz
    apply b.injOn (bf.mapsTo hz') (by simpa [strip] using bf.mapsTo hz)
    rw [step _ (bf.mapsTo hz),inv.2 hz',inv.2 hz]
  obtain ⟨ad,bd⟩ := strip_admissible bd ⟨J,q⟩ du emb c b step hol inv
  obtain ⟨lo,hi⟩ := strip_heights pos p ad c bf inv.2 sf kn kl bd
  let B : Cylinder (∅ : Set Z) := ⟨L,1,p,one_pos,g ∘ u ∘ φ,hol,fun _ _ => notMem_empty _,
    deck_relation emb g b step⟩
  have bm : B.modulus = L := div_one _
  refine ⟨B,?_,?_⟩
  · change (g ∘ u ∘ φ) '' strip L = g '' A.region
    rw [image_comp,image_comp,b.image_eq,im]
  · rw [bm,div_le_iff₀' (zero_lt_one.trans_le le)]
    exact ⟨lo,hi⟩

theorem Solves.ring_of_norm_le (sol : Solves μ g) {k : ℝ} (mk : ‖μ.val‖ ≤ k)
    (kl : k < 1) : RingQC ((1+k)/(1-k)) g :=
  (sol.patch_bound mk).ring sol.1 ((norm_nonneg _).trans mk) kl

theorem Solves.ring (sol : Solves μ g) :
    RingQC ((1+‖μ.val‖)/(1-‖μ.val‖)) g :=
  sol.ring_of_norm_le le_rfl μ.property.2

end Quasiconformal.Tensor
end
