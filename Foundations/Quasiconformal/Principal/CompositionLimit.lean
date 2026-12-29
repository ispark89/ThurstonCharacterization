/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.CompositionBound
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

def SmoothLimit (f : ℂ ≃ₜ ℂ) :=
  ∃ K : ℝ, 0 < K ∧ ∃ F : ℕ → ℂ ≃ₜ ℂ,
    Tendsto (fun n => asMap (F n)) atTop (𝓝 (asMap f)) ∧ ∀ n z, AtBound K (F n) z

theorem SmoothLimit.admissible {f : ℂ ≃ₜ ℂ} (h : SmoothLimit f) : Admissible univ f := by
  obtain ⟨K,k,F,t,b⟩ := h
  apply analytic_compactness (F := fun n => ⇑(F n)) k f.isHomeomorph
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t)
  exact fun n => ⟨(F n).isHomeomorph,contDiff_iff_contDiffAt.mpr (fun z => (b n z).1),
    fun z => (b n z).2⟩

theorem SmoothLimit.trans {f g : ℂ ≃ₜ ℂ} (a : SmoothLimit f) (b : SmoothLimit g) :
    SmoothLimit (f.trans g) := by
  obtain ⟨J,j,F,t,c⟩ := a
  obtain ⟨K,k,G,u,d⟩ := b
  refine ⟨K*J,mul_pos k j,fun n => (F n).trans (G n),?_,fun n z =>
    (d n (F n z)).comp (c n z)⟩
  exact (ContinuousMap.continuous_comp'.tendsto _).comp (t.prodMk_nhds u)

theorem centered_equation {μ : Coeff} {g : ℂ ≃ₜ ℂ} (e : PlaneEquation μ g) :
    PlaneEquation μ (centered g) := by
  filter_upwards [e] with z h
  have d : HasFDerivAt (centered g) (fderiv ℝ g z) z := h.1.hasFDerivAt.sub_const _
  exact ⟨d.differentiableAt,by rw [d.fderiv]; exact h.2⟩

theorem compact_pair {μ : Coeff} {R : ℝ} (rp : 0 < R) (s : Supported R μ)
    (small : ‖μ‖ < 1) :
    ∃ f : ℂ ≃ₜ ℂ, PlaneEquation μ f ∧ Admissible univ f ∧
      SmoothLimit (centered f) ∧ SmoothLimit (inverted f) := by
  obtain ⟨h,a,_,e⟩ := compact_mrmt rp s small
  let f := h.homeomorph (principalAt R μ)
  obtain ⟨k,mk,kl⟩ := exists_between small
  obtain ⟨ν,b,_,t,c⟩ := principal_approximation rp s mk kl
  let F (n) := (c n).1.homeomorph (principalAt R (ν n))
  let K := (1+k)/(1-k)
  have kp : 1 ≤ K := by
    unfold K; rw [le_div_iff₀ (sub_pos.mpr kl)]; linarith [norm_nonneg μ]
  have co : Tendsto (fun n => asMap (F n)) atTop (𝓝 (asMap f)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr t
  have bd (n z) : AtBound K (F n) z := ⟨(c n).2.1.contDiffAt,(c n).2.2 z⟩
  refine ⟨f,e.mono (fun _ p => ⟨p.1,p.2.1⟩),a,
    ⟨K,zero_lt_one.trans_le kp,fun n => centered (F n),centered_limit co,
      fun n z => center_bound (bd n z)⟩,
    K,zero_lt_one.trans_le kp,fun n => inverted (F n),inverted_limit co,fun n =>
      inverted_bound kp (bd n) ?_⟩
  obtain ⟨_,ad,_,eq⟩ := compact_mrmt rp (b n).2.1 ((b n).1.trans_lt kl)
  exact outside_hol (b n).2.1 ad (eq.mono fun _ p => ⟨p.1,p.2.1⟩)

end Quasiconformal.AhlforsBers
end
