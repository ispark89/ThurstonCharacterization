/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.GeometryBase
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Surface Surface.FiniteType
/-! # Descending a Bers projection through the coefficient quotient -/
open Set Filter Topology Function Surface
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Deformation

variable {B E : Type} {T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace T]

/-- A Bers map on a coefficient ball. Only one regular point of each
fiber is needed. This statement concerns the coefficient domain. -/
def BersData (p : B → T) (β : B → E) : Prop :=
  IsQuotientMap ((Metric.ball (0:B) 1).domRestrict p) ∧
  DifferentiableOn ℂ β (Metric.ball (0:B) 1) ∧
  (∀ x ∈ Metric.ball (0:B) 1, ∀ y ∈ Metric.ball (0:B) 1, β x = β y ↔ p x = p y) ∧
  ∀ t : T, ∃ x ∈ Metric.ball (0:B) 1, p x = t ∧
    ∃ L : B →L[ℂ] E, HasStrictFDerivAt β L x ∧ Surjective L

/-- Surjective strict differentials imply openness of the descended map. -/
theorem BersData.embedding {p : B → T} {β : B → E} (h : BersData p β) :
    ∃ f : T → E, IsOpenEmbedding f ∧ EqOn (f ∘ p) β (Metric.ball (0:B) 1) := by
  obtain ⟨q,d,fib,reg⟩ := h
  let D := Metric.ball (0:B) 1
  let := FiniteDimensional.completeSpace ℂ E
  choose u hu hit sur using reg
  let f := β ∘ u
  have eq : EqOn (f ∘ p) β D := fun x hx =>
    (fib _ (hu (p x)) _ hx).mpr (hit _)
  have inj : Injective f := fun i j e =>
    (hit i).symm.trans (((fib _ (hu i) _ (hu j)).mp e).trans (hit j))
  have cf : Continuous f := by
    apply q.continuous_iff.mpr
    have ct := continuousOn_iff_continuous_domRestrict.mp d.continuousOn
    exact ct.congr (fun x => (eq x.property).symm)
  refine ⟨f,IsOpenEmbedding.of_continuous_injective_isOpenMap cf inj ?_,eq⟩
  intro U o
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨L,dl,sl⟩ := sur t
  have nb : (D.domRestrict p) ⁻¹' U ∈ 𝓝 (⟨u t,hu t⟩ : D) :=
    q.continuous.continuousAt (o.mem_nhds (show p (u t) ∈ U by rwa [hit t]))
  have near := (Metric.isOpen_ball (x := (0:B)) (ε := 1)).isOpenEmbedding_subtypeVal
  have v := near.isOpenMap.image_mem_nhds nb
  change f '' U ∈ 𝓝 (β (u t))
  rw [← dl.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sl)]
  apply mem_of_superset v
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨p x,hx,eq x.property⟩


theorem BersData.atlas {p : B → T} {β : B → E} (h : BersData p β) :
    ∃ A : ChartedSpace E T, (letI := A; IsManifold 𝓘(ℂ,E) ω T) ∧
      ∀ t : T, (A.chartAt t).source = univ ∧
        EqOn (A.chartAt t ∘ p) β (Metric.ball (0:B) 1) := by
  obtain ⟨f,hf,eq⟩ := h.embedding
  let : Nonempty T := ⟨p 0⟩
  let e := hf.toOpenPartialHomeomorph f
  let A : ChartedSpace E T := {
    atlas := {e}
    chartAt := fun _ => e
    mem_chart_source := fun _ => trivial
    chart_mem_atlas := fun _ => rfl }
  exact ⟨selectedCharts A,analytic_of_chart_agreement A (fun _ _ _ _ _ => rfl),
    fun _ => ⟨rfl,eq⟩⟩

/-- In positive genus the Bers model already supplies the preferred charts.
The additional label normalization is a genus-zero condition. -/
theorem finite_charts_of_bers {S : Type} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
    [OrientedSurface S] [CompactSpace S] {P : Set S} (fin : P.Finite) (ft : Surface.HasFiniteType S)
    {g : ℕ} (pos : g ≠ 0) (p : B → TeichmullerSpace S P) (β : B → Model g P)
    (h : letI := metric fin ft; BersData p β) :
    letI := metric fin ft
    ∃ A : ChartedSpace (Model g P) (TeichmullerSpace S P),
      letI := A
      Preferred g fin ft A ∧ IsManifold 𝓘(ℂ,Model g P) ω (TeichmullerSpace S P) := by
  let := metric fin ft
  obtain ⟨A,anal,_⟩ := h.atlas
  exact ⟨A,fun hz => (pos hz).elim,anal⟩

end Teichmuller.Deformation
end
