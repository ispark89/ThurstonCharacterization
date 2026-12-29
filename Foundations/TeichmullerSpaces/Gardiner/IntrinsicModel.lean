/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DifferentialJets
@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner.Jets
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} [Finite P]
  (A : PreferredPacking X) (cov : A.Covers)

include cov in
theorem norm_zero (q : space P) (h : A.totalMass (form q) = 0) : q = 0 := by
  apply Subtype.ext
  funext e z
  change q.val e z = 0
  rw [← coeff q]
  by_cases m : z ∉ e.val.target ∨ e.val.symm z ∈ P
  · exact (form q).zero_off _ _ m
  push Not at m
  have b := PreferredPacking.pack_bound A.coord A.piece A.measurable A.inside cov
    (form q) (m := 1) (fun _ => e) (fun _ => e.val.target)
    (fun _ => e.val.open_target.measurableSet) (fun _ => Subset.rfl)
    (fun i j n => (n (Subsingleton.elim i j)).elim)
  have eq : (∫ w in e.val.target, ‖(form q).coeff e w‖) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => norm_nonneg _)
    simpa using (b.trans_eq h)
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    ((form q).integrable e)).mp eq
  by_contra ne
  have ev := ((form q).analytic e z m.1 m.2).continuousAt.eventually_ne ne
  have a := (ae_restrict_iff' e.val.open_target.measurableSet).mp ae
  have null : volume {w | ¬ (w ∈ e.val.target → ‖(form q).coeff e w‖ = 0)} = 0 :=
    ae_iff.mp a
  apply (volume.measure_pos_of_mem_nhds (x := z) _).ne' null
  filter_upwards [ev,e.val.open_target.eventually_mem m.1] with w hw t
  exact fun k => hw (norm_eq_zero.mp (k t))

include cov in
theorem core (P : Set X) [Finite P] :
    letI : Norm (space P) := ⟨fun q => A.totalMass (form q)⟩
    NormedSpace.Core ℂ (space P) := by
  let : Norm (space P) := ⟨fun q => A.totalMass (form q)⟩
  constructor
  · constructor
    · exact fun q => Finset.sum_nonneg (s := Finset.univ) fun i _ => A.mass_nonneg (form q) i
    · intro c q
      change A.totalMass (form (c • q)) = ‖c‖ * A.totalMass (form q)
      simp only [PreferredPacking.totalMass,PreferredPacking.mass,coeff,Submodule.coe_smul_of_tower,
        Pi.smul_apply,smul_eq_mul,norm_mul,integral_const_mul,Finset.mul_sum]
    · intro q r
      change A.totalMass (form (q+r)) ≤ A.totalMass (form q) + A.totalMass (form r)
      unfold PreferredPacking.totalMass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      unfold PreferredPacking.mass
      rw [← integral_add (A.mass_integrable (form q) i) (A.mass_integrable (form r) i)]
      apply integral_mono (A.mass_integrable _ i)
        ((A.mass_integrable _ i).add (A.mass_integrable _ i))
      intro z
      simp only [coeff,Pi.add_apply,Submodule.coe_add]
      exact norm_add_le _ _
  intro q
  change A.totalMass (form q) = 0 ↔ q = 0
  refine ⟨norm_zero A cov q,?_⟩
  rintro rfl
  simp [PreferredPacking.totalMass,PreferredPacking.mass,coeff]


@[instance_reducible] def group (cov : A.Covers) (P : Set X) [Finite P] :
    NormedAddCommGroup (space P) :=
  letI : Norm (space P) := ⟨fun q => A.totalMass (form q)⟩
  NormedAddCommGroup.ofCore (core A cov P)

@[instance_reducible] def normed (cov : A.Covers) (P : Set X) [Finite P] :
    letI := group A cov P
    NormedSpace ℂ (space P) :=
  letI := group A cov P
  NormedSpace.ofCore (core A cov P)

def model (cov : A.Covers) (P : Set X) [Finite P] :
    letI := group A cov P
    letI := normed A cov P
    A.Model (P := P) (space P) := by
  letI := group A cov P
  letI := normed A cov P
  refine ⟨form,?_,?_,fun _ => rfl⟩
  · intro q r e z
    simp only [coeff,Submodule.coe_add,Pi.add_apply]
  · intro c q e z
    simp only [coeff,Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul]

end Teichmuller.Gardiner.Jets
end
