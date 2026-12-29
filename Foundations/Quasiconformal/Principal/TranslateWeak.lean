/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalRigidity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem weak_unique {u X Y : ℂ → ℂ} {a : ℂ} (hx : IsWeakPartial univ u a X)
    (hy : IsWeakPartial univ u a Y) (ix : LocalL2 univ X) (iy : LocalL2 univ Y) :
    X =ᵐ[volume] Y := by
  have li {f : ℂ → ℂ} (h : LocalL2 univ f) : LocallyIntegrable f volume :=
    locallyIntegrable_iff.mpr fun s hs => by
      let : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hs.measure_lt_top]⟩
      exact (h s hs (subset_univ _)).integrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq (li ix) (li iy)
  intro g dg cg
  let φ : ℂ → ℂ := fun z => (g z : ℂ)
  have d : ContDiff ℝ 1 φ := (Complex.ofRealCLM.contDiff.comp (dg.of_le (by simp)))
  have c : HasCompactSupport φ := cg.comp_left (g := Complex.ofReal) (by simp)
  have e := neg_injective ((hx φ d c (subset_univ _)).symm.trans (hy φ d c (subset_univ _)))
  simpa only [Measure.restrict_univ,φ,Complex.real_smul,mul_comm] using e

theorem weak_shift {u X : ℂ → ℂ} {a : ℂ} (hx : IsWeakPartial univ u a X) (w : ℂ) :
    IsWeakPartial univ (fun z => u (z+w)) a (fun z => X (z+w)) := by
  intro φ d c _
  let ψ := fun z => φ (z-w)
  have dc : ContDiff ℝ 1 ψ := d.comp (contDiff_id.sub contDiff_const)
  have cc : HasCompactSupport ψ := c.comp_homeomorph (Homeomorph.subRight w)
  have h := hx ψ dc cc (subset_univ _)
  simp only [Measure.restrict_univ] at h ⊢
  rw [← integral_add_right_eq_self _ w, ← integral_add_right_eq_self (fun z => X z * ψ z) w] at h
  have e (z : ℂ) : fderiv ℝ ψ (z+w) = fderiv ℝ φ z := by
    have t := ((d.differentiable one_ne_zero _).hasFDerivAt.comp (z+w)
      ((hasFDerivAt_id (𝕜 := ℝ) (z+w)).sub_const w))
    simpa [ψ,Function.comp_def] using t.fderiv
  simpa only [e,show ∀ z, ψ (z+w) = φ z from fun z => by simp [ψ]] using h

theorem potential_shift {f g : PlaneLp 2} (w : ℂ)
    (eq : ∀ᵐ z : ℂ, g z = f (z+w)) (x : ℂ) :
    cauchyPotential g x = cauchyPotential f (x+w) := by
  unfold cauchyPotential
  congr 1
  rw [← integral_add_right_eq_self (fun z => (z-(x+w))⁻¹ * f z) w]
  apply integral_congr_ae
  filter_upwards [eq] with z h
  simp [h]

theorem beurling_shift {p q : ℝ} (hpq : p.HolderConjugate q) (q2 : q < 2)
    {f g : PlaneLp 2} (w : ℂ) (eq : ∀ᵐ z : ℂ, g z = f (z+w))
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (R : ℝ) (sf : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0)
    (sg : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → g z = 0) :
    ∀ᵐ z : ℂ, beurlingL2 g z = beurlingL2 f (z+w) := by
  have t := weak_shift (cauchyPotential_partial_x hpq q2 f hf R sf) w
  rw [← show cauchyPotential g = fun z => cauchyPotential f (z+w) from funext (potential_shift w eq)] at t
  have e := weak_unique (cauchyPotential_partial_x hpq q2 g hg R sg) t
    (localL2_memLp ((Lp.memLp _).add (Lp.memLp _)))
    (localL2_memLp (memLp_add_translate ((Lp.memLp _).add (Lp.memLp _)) w))
  filter_upwards [e,eq] with z h k
  exact add_right_cancel (h.trans (congrArg (beurlingL2 f (z+w) + ·) k.symm))

end Quasiconformal.AhlforsBers
end
