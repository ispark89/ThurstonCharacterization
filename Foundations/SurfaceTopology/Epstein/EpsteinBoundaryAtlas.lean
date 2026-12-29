/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBoundaryStrip

@[expose] public section
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] {B : Set S}

def axis (t : ℝ) : HalfPlane := ⟨(0,t),le_rfl⟩
theorem continuous_axis : Continuous axis := by
  apply Continuous.subtype_mk
  fun_prop

omit [T2Space S] in
/-- Restrict a boundary chart to its boundary axis. -/
theorem BoundaryCharts.line_chart (h : BoundaryCharts B) (x : B) :
    ∃ d : OpenPartialHomeomorph B ℝ, x ∈ d.source := by
  classical
  obtain ⟨c,src,zero,core⟩ := h.chart x
  let U : Set B := Subtype.val ⁻¹' c.source
  let V : Set ℝ := axis ⁻¹' c.target
  have vu (t : ℝ) (m : t ∈ V) : c.symm (axis t) ∈ B := by
    apply (core _ (c.map_target m)).mpr
    rw [c.right_inv m]
    rfl
  let f (y : B) : ℝ := (c y.val).val.2
  let g (t : ℝ) : B := if m : t ∈ V then ⟨c.symm (axis t),vu t m⟩ else x
  have ge (t : ℝ) (m : t ∈ V) : (g t).val = c.symm (axis t) := by simp [g,m]
  have cu (y : B) (m : y ∈ U) : axis (f y) = c y.val :=
    Subtype.ext (Prod.ext ((core y.val m).mp y.property).symm rfl)
  let d : OpenPartialHomeomorph B ℝ :=
    { toFun := f
      invFun := g
      source := U
      target := V
      map_source' := fun y m => show axis (f y) ∈ c.target by rw [cu y m]; exact c.map_source m
      map_target' := fun t m => show (g t).val ∈ c.source by rw [ge t m]; exact c.map_target m
      left_inv' := fun y m => Subtype.ext (by rw [ge _ (show axis (f y) ∈ c.target by
        rw [cu y m]; exact c.map_source m),cu y m,c.left_inv m])
      right_inv' := fun t m => by change (c (g t).val).val.2 = t; rw [ge t m,c.right_inv m]; rfl
      continuousOn_toFun := continuous_snd.comp_continuousOn
        (continuous_subtypeVal.comp_continuousOn (c.continuousOn.comp continuous_subtypeVal.continuousOn (fun _ m => m)))
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        apply continuous_induced_rng.mpr
        exact ((c.continuousOn_symm.comp continuous_axis.continuousOn (fun _ m => m)).comp_continuous
          continuous_subtypeVal (fun t => t.property)).congr (fun t => (ge t.val t.property).symm)
      open_source := c.open_source.preimage continuous_subtypeVal
      open_target := c.open_target.preimage continuous_axis }
  exact ⟨d,src⟩

@[instance_reducible] def BoundaryCharts.boundaryAtlas (h : BoundaryCharts B) : ChartedSpace ℝ B where
  atlas := univ
  chartAt x := (h.line_chart x).choose
  mem_chart_source x := (h.line_chart x).choose_spec
  chart_mem_atlas _ := mem_univ _

omit [T2Space S] in
theorem BoundaryCharts.exhaustion [SecondCountableTopology S] (h : BoundaryCharts B) :
    Nonempty (CompactExhaustion B) := by
  let := h.boundaryAtlas
  let := ChartedSpace.locallyCompactSpace ℝ B
  exact ⟨CompactExhaustion.choice B⟩

end Surface.Epstein
end
