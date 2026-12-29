/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.ReflectCoeff
public import Foundations.Quasiconformal.Principal.SymPlane
public import Foundations.Quasiconformal.Principal.StripLines
public import Foundations.RiemannSurfaces.Cylinders.StripHeights

@[expose] public section
open MeasureTheory Set Filter Topology Complex Function
open scoped ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface Surface.Weyl Surface.Beltrami RiemannSurface.Cylinders

/-- Solve a periodic strip equation and compare heights using the forward
directional energy estimate. The global map is recentered by a translation. -/
theorem straighten_strip {H k : ℝ} (hp : 0 < H) (kn : 0 ≤ k) (kl : k < 1)
    {m : ℂ → ℂ} (me : Measurable m) (bd : ∀ z, ‖m z‖ ≤ k)
    (per : ∀ z ∈ strip H, m (z+1) = m z) :
    ∃ (L : ℝ) (g : ℂ ≃ₜ ℂ), 0 < L ∧ BijOn g (strip H) (strip L) ∧
      (∀ z, g (z+1) = g z + 1) ∧ Admissible univ g ∧
      (∀ᵐ z : ℂ, z ∈ strip H → dbar (fderiv ℝ g z) = m z * dz (fderiv ℝ g z)) ∧
      H ≤ ((1+k)/(1-k))*L ∧ L ≤ ((1+k)/(1-k))*H := by
  obtain ⟨ν,n,e,p,t,b⟩ := reflect_coeff hp kn me bd per
  have small := n.trans_lt kl
  obtain ⟨f,a,_⟩ := global_plane ν small
  have step := plane_step small a p
  have top := plane_reflect small a step H t
  have bot := plane_reflect small a step (-H) (by simpa [sub_eq_add_neg] using b)
  simp only [ofReal_neg,neg_mul,← sub_eq_add_neg] at bot
  obtain ⟨L,w,lp,j⟩ := strip_lines hp a.1 top bot
  let g := f.trans (Homeomorph.addRight w)
  have bij : BijOn g (strip H) (strip L) := j
  have trans (z : ℂ) : g (z+1) = g z + 1 := by
    change f (z+1) + w = f z + w + 1
    rw [step,add_right_comm]
  have ad : Admissible univ g :=
    a.2.2.1.comp isOpen_univ (φ := fun z => z + w) (contDiff_id.add contDiff_const)
  have eq : ∀ᵐ z : ℂ, z ∈ strip H → dbar (fderiv ℝ g z) = m z * dz (fderiv ℝ g z) := by
    filter_upwards [a.2.2.2,e] with z h hz mem
    have der : HasFDerivAt g (fderiv ℝ f z) z := h.1.hasFDerivAt.add_const w
    rw [der.fderiv,h.2,hz mem]
  have c : Admissible (strip H) g :=
    ⟨ad.1.mono (subset_univ _),ad.2.1.mono fun _ h _ => h trivial,
      fun s cp _ => ad.2.2 s cp (subset_univ _)⟩
  refine ⟨L,g,lp,bij,trans,ad,eq,strip_heights hp lp c g.symm.continuous.continuousOn bij
    (fun z _ => g.symm_apply_apply z) (fun z _ => trans z) kn kl ?_⟩
  filter_upwards [eq] with z h hz
  rw [h hz,norm_mul]
  exact mul_le_mul_of_nonneg_right (bd z) (norm_nonneg _)

end Quasiconformal.AhlforsBers
end
