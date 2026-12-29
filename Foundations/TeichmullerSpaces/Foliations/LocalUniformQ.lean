/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
open Surface Surface.FiniteType
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Foliations

namespace MF
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}
  {T : Type} [TopologicalSpace T]

/-- Continuity in the topology of locally uniform convergence on compact chart
pieces of the punctured surface. -/
def CompactConvergence (F : T → QuadraticDifferential P) : Prop :=
  ∀ t : T, ∀ e : Coordinate X, ∀ K : Set X, IsCompact K → K ⊆ e.val.source ∩ Pᶜ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 t, ∀ z ∈ K,
      dist ((F u).coeff e (e.val z)) ((F t).coeff e (e.val z)) < ε

/-- No first countability assumption on the parameter space. Use countably
many compact chart neighborhoods on X to extract a sequence. -/
theorem select_coefficients [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (fin : P.Finite) {F : T → QuadraticDifferential P} (ct : CompactConvergence F)
    {D : Set T} {t : T} (cl : t ∈ closure D) :
    ∃ a : ℕ → T, (∀ n, a n ∈ D) ∧ ∀ z ∉ P, ∀ e : Coordinate X, z ∈ e.val.source →
      Tendsto (fun n => (F (a n)).coeff e (e.val z)) atTop (𝓝 ((F t).coeff e (e.val z))) := by
  classical
  let e (x : X) : Coordinate X := ⟨chartAt ℂ x, chart_mem_atlas _ _⟩
  have localK (x : X) (hx : x ∈ Pᶜ) : ∃ K : Set X, IsCompact K ∧
      x ∈ interior K ∧ K ⊆ (e x).val.source ∩ Pᶜ :=
    exists_compact_subset ((e x).val.open_source.inter fin.isClosed.isOpen_compl)
      ⟨mem_chart_source _ _,hx⟩
  choose! K hK hmem sub using localK
  obtain ⟨s,sc,ss,cov⟩ := (HereditarilyLindelofSpace.isLindelof (Pᶜ : Set X)).elim_nhds_subcover K
    (fun x hx => mem_interior_iff_mem_nhds.mp (hmem x hx))
  let : Countable ↥s := sc.to_subtype
  obtain ⟨J,hJ⟩ := exists_seq_tendsto (atTop : Filter (Finset ↥s))
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have small (n : ℕ) : ∀ᶠ u in 𝓝 t, ∀ i ∈ J n, ∀ z ∈ K i.val,
      dist ((F u).coeff (e i.val) ((e i.val).val z))
        ((F t).coeff (e i.val) ((e i.val).val z)) < r n := by
    apply (eventually_all_finset _).mpr
    intro i _
    have h := ss i.val i.property
    exact ct t _ _ (hK _ h) (sub _ h) _ (by unfold r; positivity)
  choose a ha near using fun n => ((mem_closure_iff_frequently.mp cl).and_eventually (small n)).exists
  refine ⟨a,ha,?_⟩
  intro z hz g hg
  obtain ⟨x,hx,zx⟩ := mem_iUnion₂.mp (cov hz)
  have xe := (sub x (ss x hx) zx).1
  have lim : Tendsto (fun n => (F (a n)).coeff (e x) ((e x).val z)) atTop
      (𝓝 ((F t).coeff (e x) ((e x).val z))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let i : ↥s := ⟨x,hx⟩
    filter_upwards [hJ.eventually (eventually_ge_atTop ({i} : Finset ↥s)),
      rt.eventually (gt_mem_nhds pos)] with n hn lt
    exact (near n i (hn (Finset.mem_singleton_self _)) z zx).trans lt
  simp_rw [fun n => (F (a n)).overlap g (e x) z hg xe hz, (F t).overlap g (e x) z hg xe hz]
  exact lim.mul_const _

end MF
end Teichmuller.Foliations
end
