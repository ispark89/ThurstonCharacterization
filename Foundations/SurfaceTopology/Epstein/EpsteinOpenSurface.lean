/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBaer

@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  {P U : Set S} {f g : ℝ → S}

/-- Restrict the atlas as well as the preferred charts. -/
@[instance_reducible] def restricted_charts (op : IsOpen U) : ChartedSpace Plane U where
  atlas := range (open_surface op).chartAt
  chartAt := (open_surface op).chartAt
  mem_chart_source := (open_surface op).mem_chart_source
  chart_mem_atlas z := mem_range_self z

variable [SecondCountableTopology S] [OrientedSurface S]

theorem restricted_oriented (op : IsOpen U) :
    letI : ChartedSpace Plane U := restricted_charts op
    OrientedSurface U := by
  let : ChartedSpace Plane U := restricted_charts op
  let A (x : U) := chartAt Plane x.val
  let d (x : U) := chartAt Plane x
  have src (x y : U) (h : y ∈ (d x).source) : y.val ∈ (A x).source := by
    let l := op.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have v : (l.localInverseAt x).symm y ∈ (A x).source := h.2
    rwa [IsLocalHomeomorph.localInverseAt_symm] at v
  have val (x y : U) : d x y = A x y.val := by
    let l := op.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    change A x ((l.localInverseAt x).symm y) = _
    rw [IsLocalHomeomorph.localInverseAt_symm]
  constructor
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  let t := (d x).symm.trans (d y)
  let T := (A x).symm.trans (A y)

  have eq (z : Plane) (hz : z ∈ t.source) : z ∈ T.source ∧ T z = t z := by
    have w := src x _ ((d x).map_target hz.1)
    have e : A x ((d x).symm z).val = z := (val _ _).symm.trans ((d x).right_inv hz.1)
    have u : (A x).symm z = ((d x).symm z).val := (congrArg (A x).symm e.symm).trans ((A x).left_inv w)
    have t1 : z ∈ (A x).target := e ▸ (A x).map_source w
    have t2 : (A x).symm z ∈ (A y).source := by rw [u]; exact src y _ hz.2
    refine ⟨⟨t1,t2⟩,?_⟩
    change A y ((A x).symm z) = d y ((d x).symm z)
    rw [u,val]
  have h : IsOrientationPreserving T := OrientedSurface.compatible (A x)
    (chart_mem_atlas _ _) (A y) (chart_mem_atlas _ _)
  apply (orientation_iff t).mpr
  intro z hz
  refine ((orientation_iff T).mp h z (eq z hz).1).congr .rfl ?_
  filter_upwards [t.open_source.mem_nhds hz] with w hw
  exact congrArg toC (eq w hw).2

end Surface.Epstein
end

