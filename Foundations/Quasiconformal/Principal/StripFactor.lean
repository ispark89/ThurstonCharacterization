/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.AdmissiblePre
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Surface Surface.FiniteType Thurston Thurston.Sphere RiemannSurface.Cylinders
open scoped Manifold Thurston.Sphere OnePoint

/-- Weyl factorization on a finite, univalent parameter window. -/
theorem factor_window {μ : Coeff} {f g : ℂ ≃ₜ ℂ} {m p : ℂ → ℂ}
    (small : ‖μ‖ < 1) (a : NormalPlane μ f)
    (bd : ∀ z, ‖m z‖ ≤ ‖μ‖)
    (eq : ∀ᵐ z : ℂ, AnalyticAt ℂ p z → deriv p z ≠ 0 →
      dbar (fderiv ℝ (f ∘ p) z) = m z * dz (fderiv ℝ (f ∘ p) z))
    {H : ℝ} (ag : Admissible univ g)
    (eg : ∀ᵐ z : ℂ, z ∈ strip H → dbar (fderiv ℝ g z) = m z * dz (fderiv ℝ g z))
    {u : ℂ → Y} {x : ℂ}
    (window : ∃ D, IsOpen D ∧ x ∈ D ∧ D ⊆ strip H ∧
        DifferentiableOn ℂ p D ∧ InjOn p D ∧ ∀ z ∈ D, u z = (p z : Y)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f.onePointCongr ∘ u ∘ g.symm) (g x) := by
  obtain ⟨D,op,hx,sub,dp,ip,ep⟩ := window
  let w := f ∘ p ∘ g.symm
  have ad : Admissible D g :=
    ⟨ag.1.mono (subset_univ _),ag.2.1.mono fun _ h _ => h trivial,
      fun s cp _ => ag.2.2 s cp (subset_univ _)⟩
  have fac : DifferentiableAt ℂ w (g x) := by
    apply Surface.Weyl.factor op (admissible_pre op small a dp ip) ad g.injective.injOn
      (fun o _ => g.isOpenMap _ o) (w := w) (fun z _ => by simp [w]) (μ := m) _ x hx
    filter_upwards [eq,eg] with z e d h
    have an := dp.analyticAt (op.mem_nhds h)
    exact ⟨(bd z).trans_lt small,e an
      (SphereQuadratic.derivative_of_injective an (op.mem_nhds h) ip),d (sub h)⟩
  have ds := mdifferentiable_chart (I := 𝓘(ℂ)) ((0:ℂ):Y)
  rw [chart_coe] at ds
  have mem : w (g x) ∈ south.target := by
    simpa using south.map_source (show (w (g x) : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
  apply ((ds.mdifferentiableAt_symm mem).comp _ fac.mdifferentiableAt).congr_of_eventuallyEq
  have d : g.symm (g x) ∈ D := by simpa using hx
  filter_upwards [g.symm.continuous.continuousAt.eventually (op.eventually_mem d)] with t ht
  simp only [comp_apply,ep _ ht]
  rfl

end Quasiconformal.AhlforsBers
end
