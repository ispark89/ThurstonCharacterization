/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.FiniteTypeSmoothing
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19

@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType
open Quasiconformal.Tensor Surface.SphereQuadratic
open scoped Manifold ContDiff BigOperators ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
namespace PreferredPacking
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X} (A : PreferredPacking X)

def Covers : Prop := ∀ x : X, ∃ i, x ∈ (A.coord i).val.source ∧ (A.coord i).val x ∈ A.piece i

theorem tensor_ext (cover : A.Covers) {μ ν : Ball X}
    (eq : ∀ i, ∀ᵐ z ∂volume.restrict (A.piece i),
      μ.val (localParam (A.center i)) z = ν.val (localParam (A.center i)) z) : μ = ν := by
  apply Subtype.ext
  ext p
  have step (i : Fin A.n) : ∀ᵐ z : ℂ, z ∈ p.U → p.f z ∈ (A.coord i).val.source →
      (A.coord i).val (p.f z) ∈ A.piece i → μ.val p z = ν.val p z := by
    let y := A.center i
    let c := chartAt ℂ y
    let D := p.U ∩ p.f ⁻¹' c.source
    let h := c ∘ p.f
    have op : IsOpen D := by
      apply isOpen_iff_mem_nhds.mpr
      intro w hw
      exact inter_mem (p.op.mem_nhds hw.1)
        ((p.hol.mdifferentiableAt (p.op.mem_nhds hw.1)).continuousAt (c.open_source.mem_nhds hw.2))
    have dh : DifferentiableOn ℂ h D := by
      let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
      have dc := mdifferentiable_chart (I := 𝓘(ℂ)) y
      intro w hw
      exact (mdifferentiableAt_iff_differentiableAt.mp
        ((dc.mdifferentiableAt hw.2).comp w (p.hol.mdifferentiableAt (p.op.mem_nhds hw.1)))).differentiableWithinAt
    have ten (m : Ball X) := m.property.1.2 p (localParam y) D op inter_subset_left h dh
      (fun _ hw => c.map_source hw.2) (fun _ hw => (c.left_inv hw.2).symm)
    have ae := (ae_restrict_iff' (A.measurable i)).mp (eq i)
    filter_upwards [ten μ,ten ν,Surface.Beltrami.ae_preimage_on_regular h (ae_iff.mp ae)]
      with z a b u hz hs hp
    have zd : z ∈ D := ⟨hz,hs⟩
    rw [a zd,b zd]
    by_cases n : deriv h z = 0
    · simp [n]
    have v := not_not.mp (u ⟨_,(dh.analyticAt (op.mem_nhds zd)).hasStrictDerivAt,n⟩)
    rw [show μ.val (localParam y) (h z) = ν.val (localParam y) (h z) from v hp]
  filter_upwards [ae_all_iff.mpr step,μ.property.1.1 p,ν.property.1.1 p] with z h a b
  by_cases hz : z ∈ p.U
  · obtain ⟨i,hs,hi⟩ := cover (p.f z)
    exact h i hz hs hi
  exact (a hz).trans (b hz).symm

variable [T2Space X] [ConnectedSpace X] [CompactSpace X] (fin : P.Finite)
include fin in
theorem direction (cover : A.Covers) (μ : Ball X) (q : QuadraticDifferential P)
    (unit : A.totalMass q = 1) (eq : A.totalTest (asTensor μ) q = ‖μ.val‖) :
    TensorOf q ‖μ.val‖ μ := by
  have nz : ∃ x, x ∉ q.zeroLocus := by
    by_contra! bad
    have zero (i : Fin A.n) : A.mass q i = 0 := by
      unfold mass
      rw [← integral_zero (α := ℂ) (G := ℝ) (μ := volume.restrict (A.piece i))]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (A.measurable i)] with z hz
      let e := A.coord i
      have t : z ∈ e.val.target := A.inside i hz
      have h := bad (e.val.symm z) e (e.val.map_target t)
      rw [e.val.right_inv t] at h
      rw [show q.coeff (A.coord i) z = 0 from h,norm_zero]
    simp [totalMass,zero] at unit
  obtain ⟨m,hm⟩ := tensorOf_exists fin q (norm_nonneg μ.val) μ.property.2
  suffices μ = m by subst m; exact hm
  apply A.tensor_ext cover
  intro i
  let e := A.coord i
  let p := localParam (A.center i)
  have ph := A.phase_of_total_equality fin (asTensor μ) q (by rw [unit,mul_one]; exact eq) i
  have away : ∀ᵐ z : ℂ, z ∉ e.val '' q.zeroLocus :=
    ae_iff.mpr (by simp only [not_not,ofPred_mem_eq]; exact ((q.finite_zeros nz).image e.val).measure_zero volume)
  filter_upwards [ph,ae_restrict_of_ae (hm.2 p),ae_restrict_of_ae away,
    ae_restrict_mem (A.measurable i)] with z a b n hz
  have t : z ∈ e.val.target := A.inside i hz
  have ep : p.f z ∈ e.val.source := e.val.map_target t
  have ez : e.val (p.f z) = z := e.val.right_inv t
  have ne : q.coeff e z ≠ 0 := fun h =>
    n ⟨p.f z,(q.at_chart e ep).mpr (by rwa [ez]),ez⟩
  have near : e.val ∘ p.f =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem t] with w hw
    exact e.val.right_inv hw
  have r := b t e ep
  dsimp only at r
  rw [near.deriv_eq,deriv_id,one_pow,mul_one,ez] at r
  exact (a ne).trans (by rw [phase,← mul_div_assoc]; exact r.symm)

end PreferredPacking
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

variable [CompactSpace S] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] (fin : P.Finite) (A : PreferredPacking M.X)
  (C : A.Model (P := M.f '' P) Q)

theorem extremal_packed_direction (cover : A.Covers)
    (triv : TrivialDirections (M := M) (A.pairing (fin.image M.f) C))
    (a : MarkedSolution M N) (opt : a.Extremal) (pos : 0 < ‖a.μ.val‖) :
    ∃ q : Q, ‖q‖ = 1 ∧ TensorOf (C.form q) ‖a.μ.val‖ a.μ := by
  let : CompactSpace M.X := M.f.compactSpace
  let D := A.pairing (fin.image M.f) C
  obtain ⟨q,qn,hq⟩ := D.hamilton_differential (asTensor a.μ) pos
    (infinitesimal_minimum D a opt triv (relativeControl a))
  exact ⟨q,qn,A.direction (fin.image M.f) cover a.μ (C.form q) ((C.norm_eq q).trans qn) hq⟩

theorem extremal_packed_phase (cover : A.Covers)
    (triv : TrivialDirections (M := M) (A.pairing (fin.image M.f) C))
    (a : MarkedSolution M N) (opt : a.Extremal) (pos : 0 < ‖a.μ.val‖) :
    ∃ q : Q, ‖q‖ = 1 ∧ ∀ p : Param M.X, ∀ᵐ z : ℂ, z ∈ p.U →
      ∀ e : Coordinate M.X, p.f z ∈ e.val.source →
        a.μ.val p z = (‖a.μ.val‖:ℂ) *
          phase ((C.form q).coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2) := by
  obtain ⟨q,qn,h⟩ := extremal_packed_direction fin A C cover triv a opt pos
  refine ⟨-q,by rwa [norm_neg],fun p => ?_⟩
  filter_upwards [h.2 p] with z hz hu e he
  have neg := C.smul (-1) q e (e.val (p.f z))
  simp only [neg_one_smul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at neg
  rw [hz hu e he,neg,neg_mul,neg_mul,phase,map_neg,norm_neg]
  ring

end Teichmuller.Gardiner
end
