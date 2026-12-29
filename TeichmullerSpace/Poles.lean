/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Rational
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
/-! # Local pole orders and growth at infinity on the standard sphere -/
open Topology Filter Set Asymptotics Bornology
open scoped Manifold OnePoint
namespace Thurston.Sphere
noncomputable section

variable {R : Y → Y}

/-- A pole in either source coordinate has a finite positive order.
Removing that order leaves a nonvanishing analytic germ. -/
theorem poleGerm (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (hf : (R ⁻¹' {∞}).Finite)
    (x : Y) (hx : R x = ∞) :
    let a := chartAt ℂ x
    ∃ (n : ℕ) (g : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ g (a x) ∧ g (a x) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a x, g z = (z - a x)^n * south (R (a.symm z)) := by
  intro a
  have ax : x ∈ a.source := mem_chart_source _ _
  have tx := a.map_source ax
  let k := north ∘ R ∘ a.symm
  have ha : AnalyticAt ℂ k (a x) := by
    have t := analyticInCharts (p := x) (q := (∞ : Y)) h ax
      (by rw [hx]; exact mem_chart_source _ _)
    rw [chart_infty] at t
    exact t
  have zero : k (a x) = 0 := by simp only [k, Function.comp_apply, a.left_inv ax, hx, north_infty]
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by simpa only [a.left_inv ax] using (a.continuousAt_symm tx).tendsto
  have off : (R ⁻¹' {∞} \ {x})ᶜ ∈ 𝓝 x := hf.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have on : R x ∈ north.source := by rw [hx]; exact OnePoint.infty_ne_coe _
  have reg : ∀ᶠ z in 𝓝[≠] a x, k z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (a.open_target.mem_nhds tx),
      nhdsWithin_le_nhds (ht off), nhdsWithin_le_nhds
        ((h.continuous.continuousAt.tendsto.comp ht) (north.open_source.mem_nhds on))]
      with z hz az fz nz
    intro eq
    apply fz
    exact ⟨(north.injOn nz on (eq.trans (by rw [hx, north_infty]))).trans hx,
      fun he => hz ((a.right_inv az).symm.trans (congrArg a (show a.symm z = x from he)))⟩
  obtain ⟨n, g, hg, ne, he⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (fun hz => (reg.and (hz.filter_mono nhdsWithin_le_nhds)).exists.elim
      fun _ ht => ht.1 ht.2)
  have hn : 0 < n := by
    by_contra! hn
    have hh := he.self_of_nhds
    simp [Nat.eq_zero_of_le_zero hn, zero, ne.symm] at hh
  refine ⟨n, fun z => (g z)⁻¹, hn, hg.inv ne, inv_ne_zero ne, ?_⟩
  filter_upwards [reg, he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz ez hne
  have nz : R (a.symm z) ≠ ∞ := fun e => hz (by simp [k, e])
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp nz
  have kw : k z = w⁻¹ := by simp [k, ← hw]
  rw [smul_eq_mul] at ez
  have ew := congrArg Inv.inv (kw.symm.trans ez)
  rw [inv_inv, mul_inv_rev] at ew
  rw [← hw, south_coe, ew]
  have non : (z - a x)^n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
  field_simp

def affine (R : Y → Y) (z : ℂ) := south (R (z : Y))

theorem affine_analytic (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R)
    (z : ℂ) (hz : R (z : Y) ≠ ∞) : AnalyticAt ℂ (affine R) z := by
  have t := analyticInCharts (p := (z : Y)) (q := ((0 : ℂ) : Y)) h (mem_chart_source _ _)
    (by rw [chart_coe, south_source]; exact hz)
  rw [chart_coe, chart_coe, south_coe] at t
  exact t

theorem affine_growth (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (hf : (R ⁻¹' {∞}).Finite) :
    ∃ n : ℕ, affine R =O[cobounded ℂ] (· ^ n) := by
  have ex : ∃ (n : ℕ) (g : ℂ → ℂ), ContinuousAt g 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = z ^ n * south (R (north.symm z)) := by
    by_cases hx : R ∞ = ∞
    · have t := poleGerm h hf ∞ hx
      simp only [chart_infty, north_infty, sub_zero] at t
      obtain ⟨n, g, _, hg, _, eq⟩ := t
      exact ⟨n, g, hg.continuousAt, eq⟩
    · refine ⟨0, south ∘ R ∘ north.symm, ?_, by simp⟩
      have ht : (0 : ℂ) ∈ north.target := trivial
      exact (south.continuousAt (show R (north.symm 0) ∈ south.source by
        rw [north_symm_zero, south_source]; exact hx)).comp (f := R ∘ north.symm)
          (h.continuous.continuousAt.comp (f := north.symm) (north.continuousAt_symm ht))
  obtain ⟨n, g, hc, he⟩ := ex
  have hi : Tendsto Inv.inv (cobounded ℂ) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv₀_cobounded,
      (eventually_ne_cobounded _).mono fun _ hx => inv_ne_zero hx⟩
  refine ⟨n, isBigO_of_div_tendsto_nhds ?_ (g 0) ?_⟩
  · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz h0
    exact False.elim (pow_ne_zero n hz h0)
  · apply (hc.tendsto.comp tendsto_inv₀_cobounded).congr'
    filter_upwards [hi.eventually he, eventually_ne_cobounded (0 : ℂ)] with z ez hz
    change g z⁻¹ = affine R z / z ^ n
    rw [ez, show north.symm z⁻¹ = (z : Y) by
      change fromNorth z⁻¹ = _; simp [fromNorth, hz], inv_pow, mul_comm, ← div_eq_mul_inv]
    rfl

end
end Thurston.Sphere
