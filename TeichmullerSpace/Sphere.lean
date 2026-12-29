/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Uniqueness
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
/-! # The complex atlas on the one-point compactification of ℂ

Both instances are scoped to avoid conflicts with other sphere models.
-/

open Filter Topology Set
open scoped OnePoint Manifold

namespace Thurston.Sphere
noncomputable section

abbrev Y := OnePoint ℂ
def south : OpenPartialHomeomorph Y ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → Y)).symm

@[simp] theorem south_coe (z : ℂ) : south ↑z = z :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv

@[simp] theorem south_symm (z : ℂ) : south.symm z = (z : Y) := rfl
theorem south_source : south.source = {∞}ᶜ := by
  rw [OnePoint.compl_infty]
  exact OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_target _

def reciprocal : Y → ℂ
  | (z : ℂ) => z⁻¹
  | ∞ => 0

def fromNorth (z : ℂ) : Y := if z = 0 then ∞ else ↑(z⁻¹)

theorem reciprocal_cont : ContinuousOn reciprocal ({((0 : ℂ) : Y)}ᶜ) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id.inv₀ (show z ≠ 0 from fun e => hx (congrArg OnePoint.some e))

theorem continuous_fromNorth : Continuous fromNorth := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds, show fromNorth 0 = ∞ by simp [fromNorth]]
    have h := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
    apply (h.comp tendsto_inv₀_nhdsNE_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_right (show w ≠ 0 from hw)).symm
  apply (OnePoint.continuous_coe.continuousAt.comp (f := Inv.inv)
    (continuousAt_id.inv₀ hz)).congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
  exact ite_eq_right hw

def north : OpenPartialHomeomorph Y ℂ where
  toFun := reciprocal
  invFun := fromNorth
  source := {((0 : ℂ) : Y)}ᶜ
  target := univ
  map_source' := fun _ _ => trivial
  map_target' z _ := by
    by_cases h : z = 0 <;> simp [fromNorth, h]
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => simp [reciprocal, fromNorth]
    | coe z =>
      have hz : z ≠ 0 := fun e => hx (congrArg OnePoint.some e)
      simp [reciprocal, fromNorth, hz]
  right_inv' z _ := by
    by_cases h : z = 0 <;> simp [fromNorth, reciprocal, h]
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := reciprocal_cont
  continuousOn_invFun := continuous_fromNorth.continuousOn

@[simp] theorem north_coe (z : ℂ) : north ↑z = z⁻¹ := rfl
@[simp] theorem north_infty : north ∞ = 0 := rfl
@[simp] theorem north_symm_zero : north.symm 0 = ∞ := by
  change fromNorth 0 = ∞
  simp [fromNorth]

scoped instance charts : ChartedSpace ℂ Y where
  atlas := {south, north}
  chartAt x := by classical exact if x = ∞ then north else south
  mem_chart_source x := by
    split_ifs with h
    · subst x; exact OnePoint.infty_ne_coe _
    · rwa [south_source]
  chart_mem_atlas x := by split_ifs <;> simp

@[simp] theorem chart_coe (z : ℂ) : chartAt ℂ (z : Y) = south := by
  classical
  change (if (z : Y) = ∞ then north else south) = south
  simp

@[simp] theorem chart_infty : chartAt ℂ (∞ : Y) = north := by
  classical
  change (if (∞ : Y) = ∞ then north else south) = north
  simp

private theorem sameChart (e : OpenPartialHomeomorph Y ℂ) :
    AnalyticOnNhd ℂ (e.symm.trans e) (e.symm.trans e).source := by
  intro z hz
  apply (analyticAt_id (𝕜 := ℂ) (z := z)).congr
  filter_upwards [e.open_target.mem_nhds hz.1] with w hw
  exact (e.right_inv hw).symm

theorem analyticTransitions (a b : OpenPartialHomeomorph Y ℂ)
    (ha : a ∈ atlas ℂ Y) (hb : b ∈ atlas ℂ Y) :
    AnalyticOnNhd ℂ (a.symm.trans b) (a.symm.trans b).source := by
  change a ∈ ({south, north} : Set _) at ha
  change b ∈ ({south, north} : Set _) at hb
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact sameChart _
  · intro z hz
    have hn : z ≠ 0 := fun eq => hz.2 (congrArg OnePoint.some eq)
    exact analyticAt_id.inv hn
  · intro z hz
    have hn : z ≠ 0 := by
      have hm : north.symm z ∈ south.source := hz.2
      rw [south_source] at hm
      intro h
      exact hm (by rw [h, north_symm_zero]; rfl)
    apply (analyticAt_id.inv (show id z ≠ 0 from hn)).congr
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hn] with w hw
    change w⁻¹ = south (fromNorth w)
    rw [fromNorth, ite_eq_right (show w ≠ 0 from hw), south_coe]
  · exact sameChart _

open scoped ContDiff
scoped instance analytic : IsManifold 𝓘(ℂ) ω Y := by
  apply isManifold_of_contDiffOn
  intro a b ha hb
  simpa only [mfld_simps] using
    (analyticTransitions a b ha hb).contDiffOn_of_completeSpace (n := ω)

end
end Thurston.Sphere
