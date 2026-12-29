/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
/-! # An embedded circle cannot exhaust a topological sphere -/

open Set Complex
open scoped OnePoint
namespace Thurston.Jordan

private theorem real_on_circle {z : Circle} (h : (z : ℂ).im = 0) :
    z = 1 ∨ z = -1 := by
  have he := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, zero_mul, add_zero, ← sq] at he
  rcases sq_eq_one_iff.mp he with e | e
  · exact Or.inl (Subtype.ext (Complex.ext e h))
  · apply Or.inr
    apply Subtype.ext
    change (z : ℂ) = -1
    exact Complex.ext (by simpa using e) (by simpa using h)

/-- Rotate the circle so infinity maps to 1. Deleting −1 as well gives
a connected punctured plane, but the imaginary part on its image would
take both signs without vanishing. -/
theorem exists_outside {S : Type} [TopologicalSpace S] (e : S ≃ₜ OnePoint ℂ)
    {C : Set S} (a : C ≃ₜ Circle) : ∃ x, x ∉ C := by
  by_contra! h
  have he := Set.eq_univ_iff_forall.mpr h
  let t : OnePoint ℂ ≃ₜ Circle := ((e.symm.trans (Homeomorph.Set.univ S).symm).trans
    (Homeomorph.setCongr he.symm)).trans a
  let b := t.trans (Homeomorph.mulLeft (t ∞)⁻¹)
  have hi : b ∞ = 1 := inv_mul_cancel _
  let f : ℂ → Circle := fun z => b ↑z
  have cf : Continuous f := b.continuous.comp OnePoint.continuous_coe
  have inj : Function.Injective f := b.injective.comp OnePoint.coe_injective
  have miss (x : ℂ) : f x ≠ 1 :=
    fun eq => OnePoint.coe_ne_infty x (b.injective (eq.trans hi.symm))
  let U := (f ⁻¹' {(-1 : Circle)})ᶜ
  have hu : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      ((Set.finite_singleton _).preimage inj.injOn).countable).2
  let g (x : ℂ) := (f x : ℂ).im
  have cg : Continuous g := Complex.continuous_im.comp (continuous_subtypeVal.comp cf)
  have hits (z : Circle) (hz : (z : ℂ).im ≠ 0) : ∃ x ∈ U, g x = (z : ℂ).im := by
    have nz : b.symm z ≠ ∞ := by
      intro hz'
      have eq : z = 1 := (b.symm_apply_eq.mp hz').trans hi
      apply hz
      rw [eq]
      rfl
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp nz
    have fx : f x = z := (congrArg b hx).trans (b.apply_symm_apply z)
    refine ⟨x, ?_, congrArg (fun w : Circle => (w : ℂ).im) fx⟩
    intro hn
    have e' : z = -1 := fx.symm.trans hn
    exact hz (by simp [e'])
  let p : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have ep : (p : ℂ).im = 1 := rfl
  have em : (↑(-p) : ℂ).im = -1 := rfl
  obtain ⟨x, hx, ex⟩ := hits (-p) (by rw [em]; simp)
  obtain ⟨y, hy, ey⟩ := hits p (by rw [ep]; simp)
  have hz : (0 : ℝ) ∈ Icc (g x) (g y) := by rw [ex, ey, em, ep]; simp
  obtain ⟨w, hw, ew⟩ := hu.intermediate_value hx hy cg.continuousOn hz
  exact (real_on_circle (z := f w) ew).elim (miss w) hw

end Thurston.Jordan
