/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SchwarzianChain
import all Foundations.TeichmullerSpaces.Gardiner.AnalyticFilling
import Foundations.Quasiconformal.AhlforsBers.PrincipalIdentification
@[expose] public section
open Set Filter Topology Bornology Function
noncomputable section
namespace Teichmuller.Gardiner

theorem entire_linear (G : ℂ ≃ₜ ℂ) (h : Differentiable ℂ G) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, G z = a*z+b := by
  have proper : Tendsto G (cobounded ℂ) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact G.isClosedEmbedding.tendsto_cocompact
  exact Quasiconformal.AhlforsBers.entire_affine_of_proper_injOutside h proper
    isCompact_empty G.injective.injOn

theorem straighten_pole (f : ℂ ≃ₜ ℂ) (a p : ℂ) {b : ℂ} (nb : b ≠ 0)
    (hol : DifferentiableOn ℂ (f ∘ poleMap a b p ∘ f.symm) (f '' {p}ᶜ)) :
    ∃ A B : ℂ, A ≠ 0 ∧ ∀ z, (f (poleMap a b p z) - f a)⁻¹ = A*f z+B := by
  let T := (((Homeomorph.mulLeft₀ b nb).trans (Homeomorph.addLeft a)).trans f).trans
    (Homeomorph.subRight (f a))
  have tz : T 0 = 0 := by change f (a+b*0)-f a = 0; simp
  let G := ((f.symm.trans (Homeomorph.subRight p)).trans (reciprocal_homeomorph T tz))
  have eq : (G : ℂ → ℂ) = fun z => (f (poleMap a b p (f.symm z)) - f a)⁻¹ := rfl
  have reg (z : ℂ) (hz : z ≠ f p) : DifferentiableAt ℂ G z := by
    have m : f.symm z ≠ p := fun h => hz (f.symm_apply_eq.mp h)
    have mem : z ∈ f '' ({p}ᶜ : Set ℂ) := ⟨f.symm z,m,f.apply_symm_apply _⟩
    have d := hol.differentiableAt ((f.isOpenMap _ isClosed_singleton.isOpen_compl).mem_nhds mem)
    have n : f (poleMap a b p (f.symm z)) - f a ≠ 0 := by
      apply sub_ne_zero.mpr
      apply f.injective.ne
      simp [poleMap,nb,sub_ne_zero.mpr m]
    rw [eq]
    exact (d.sub_const (f a)).inv n
  have allD : Differentiable ℂ G := by
    intro z
    by_cases hz : z = f p
    · subst z
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_mem_nhdsWithin.mono reg) G.continuous.continuousAt).differentiableAt
    exact reg z hz
  obtain ⟨A,B,n,e⟩ := entire_linear G allD
  exact ⟨A,B,n,fun z => by simpa only [eq,f.symm_apply_apply] using e (f z)⟩

end Teichmuller.Gardiner
end
