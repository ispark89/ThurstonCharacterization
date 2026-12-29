/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.WeillRecovery
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
@[expose] public section
open Set Filter Topology
noncomputable section
namespace Teichmuller.Gardiner

def schwarz (f : ℂ → ℂ) (z : ℂ) :=
  iteratedDeriv 3 f z / deriv f z - (3/2:ℂ)*(iteratedDeriv 2 f z / deriv f z)^2

theorem schwarz_comp {f g : ℂ → ℂ} {z : ℂ} (a : AnalyticAt ℂ f z)
    (b : AnalyticAt ℂ g (f z)) (n : deriv f z ≠ 0) (m : deriv g (f z) ≠ 0) :
    schwarz (g ∘ f) z = schwarz g (f z) * deriv f z ^ 2 + schwarz f z := by
  unfold schwarz
  rw [iteratedDeriv_comp_three (b.contDiffAt) (a.contDiffAt),
    iteratedDeriv_comp_two (b.contDiffAt) (a.contDiffAt),
    deriv_comp z b.differentiableAt a.differentiableAt]
  field_simp
  ring

theorem schwarz_affine (a b z : ℂ) : schwarz (fun x => a*x+b) z = 0 := by
  have e : deriv (fun x : ℂ => a*x+b) = fun _ => a := by
    funext t
    simp
  simp [schwarz,iteratedDeriv_succ,e]

def poleMap (a b p z : ℂ) := a + b * (z-p)⁻¹

theorem pole_analytic (a b : ℂ) {p z : ℂ} (h : z ≠ p) :
    AnalyticAt ℂ (poleMap a b p) z :=
  analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv
    (sub_ne_zero.mpr h)))

theorem pole_deriv (a b : ℂ) {p z : ℂ} (h : z ≠ p) :
    deriv (poleMap a b p) z = -b / (z-p)^2 := by
  have d := ((((hasDerivAt_id' z).sub_const p).inv (sub_ne_zero.mpr h)).const_mul b).const_add a
  rw [show deriv (poleMap a b p) z = _ from d.deriv]
  ring

theorem schwarz_pole (a : ℂ) {b p z : ℂ} (nb : b ≠ 0) (h : z ≠ p) :
    schwarz (poleMap a b p) z = 0 := by
  have n := sub_ne_zero.mpr h
  have d2 (x : ℂ) (hx : x ≠ p) :
      deriv (deriv (poleMap a b p)) x = 2*b / (x-p)^3 := by
    have eq : deriv (poleMap a b p) =ᶠ[𝓝 x] fun y => -b/(y-p)^2 :=
      (eventually_ne_nhds hx).mono (fun _ hy => pole_deriv a b hy)
    have m := sub_ne_zero.mpr hx
    rw [eq.deriv_eq,show deriv (fun y => -b/(y-p)^2) x = _ from ((hasDerivAt_const x (-b)).div (((hasDerivAt_id' x).sub_const p).pow 2)
      (pow_ne_zero _ m)).deriv]
    simp only [Pi.pow_apply]
    field_simp
    ring
  have e : deriv (deriv (poleMap a b p)) =ᶠ[𝓝 z] fun y => 2*b/(y-p)^3 :=
    (eventually_ne_nhds h).mono d2
  simp only [schwarz,show 3 = 2+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [e.deriv_eq,show deriv (fun y => 2*b/(y-p)^3) z = _ from ((hasDerivAt_const z (2*b)).div (((hasDerivAt_id' z).sub_const p).pow 3)
    (pow_ne_zero _ n)).deriv,d2 z h,pole_deriv a b h]
  simp only [Pi.pow_apply]
  field_simp
  ring

end Teichmuller.Gardiner
end
