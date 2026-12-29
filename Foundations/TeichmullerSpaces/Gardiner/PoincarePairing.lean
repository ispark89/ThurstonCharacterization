/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PoincareSeries

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor Surface.Beltrami Surface.SphereQuadratic

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {D U : Set ℂ} {p : ℂ → X}

namespace CoverParameters
variable (C : CoverParameters D p)

/-- Pulling a lifted tensor back along an inverse branch gives the
original chart coefficient almost everywhere. -/
theorem inverse_branch_compat (η : tensors X) (a : Param X) (op : IsOpen U) (sub : U ⊆ a.U)
    {g : ℂ → ℂ} (hol : DifferentiableOn ℂ g U) (inj : InjOn g U) (maps : MapsTo g U D)
    (comm : EqOn (p ∘ g) a.f U) :
    ∀ᵐ z : ℂ, z ∈ U →
      C.lift η (g z) * (‖deriv g z‖^2 : ℝ) = η.val a z * deriv g z ^ 2 := by
  let V (i : ℕ) := U ∩ g ⁻¹' (C.param i).U
  have o (i : ℕ) : IsOpen (V i) :=
    hol.continuousOn.isOpen_inter_preimage op (C.param i).op
  have reg : ∀ z ∈ U, deriv g z ≠ 0 :=
    fun z hz => derivative_of_injective (hol.analyticAt (op.mem_nhds hz)) (op.mem_nhds hz) inj
  have tr (i : ℕ) := η.property.2 a (C.param i) (V i) (o i)
    (inter_subset_left.trans sub) g (hol.mono inter_subset_left) (fun _ hz => hz.2)
    (fun z hz => (comm hz.1).symm.trans (C.agrees i hz.2).symm)
  have ae (i : ℕ) : ∀ᵐ z : ℂ, z ∈ U → g z ∈ (C.param i).U →
      C.lift η (g z) = η.val (C.param i) (g z) := by
    filter_upwards [ae_preimage_on_regular g (ae_iff.mp ((C.lift_matches η).2 i))]
      with z h hz hi
    exact (not_not.mp (h ⟨_, (hol.analyticAt (op.mem_nhds hz)).hasStrictDerivAt, reg z hz⟩)) hi
  filter_upwards [ae_all_iff.mpr tr,ae_all_iff.mpr ae] with z t b hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.cover (maps hz))
  rw [t i ⟨hz,hi⟩, b i hz hi]
  have d := reg z hz
  have e := Complex.conj_mul' (deriv g z)
  push_cast
  rw [← e]
  field_simp


theorem inverse_sheets_pairing {ι : Type} [Countable ι] (B : InverseSheets ι U D)
    (a : Param X) (sub : U ⊆ a.U) (comm : ∀ i, EqOn (p ∘ B.branch i) a.f U)
    (k : ℂ → ℂ) (ik : IntegrableOn k D) (η : tensors X)
    {E : Set ℂ} (me : MeasurableSet E) (se : E ⊆ U) :
    (∫ z in E, η.val a z * B.trace k z) = ∫ w in B.lifted E, C.lift η w * k w := by
  apply B.trace_pairing k me se ik
  intro i
  filter_upwards [ae_restrict_mem me,ae_restrict_of_ae
    (C.inverse_branch_compat η a B.open_base sub (B.hol i) (B.inj i) (B.maps i) (comm i))] with z hz h
  exact h (se hz)

end CoverParameters

/-- The fourth Cauchy power is the holomorphic, integrable
quadratic coefficient whose trace occurs in the Bers derivative. -/
def bersKernel (w z : ℂ) := ((z-w)^4)⁻¹

theorem bersKernel_hol {w : ℂ} (hw : w.im < 0) :
    DifferentiableOn ℂ (bersKernel w) Collar.halfPlane := by
  intro z hz
  have h : z - w ≠ 0 := by
    intro e
    have h' : 0 < z.im := hz
    rw [sub_eq_zero.mp e] at h'
    linarith
  exact ((differentiableAt_id.sub (differentiableAt_const w)).pow 4 |>.inv (pow_ne_zero _ h)).differentiableWithinAt

theorem bersKernel_integrable {w : ℂ} (hw : w.im < 0) :
    IntegrableOn (bersKernel w) Collar.halfPlane := by
  apply ((upper_cubic hw).const_mul (-w.im)⁻¹).mono'
  · exact ((by unfold bersKernel; fun_prop : Measurable (bersKernel w))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_const Complex.continuous_im).measurableSet] with z hz
  have a := Complex.abs_im_le_norm (z-w)
  have b : 0 < z.im := hz
  rw [Complex.sub_im,abs_of_nonneg (by linarith : 0 ≤ z.im-w.im)] at a
  have zn : 0 < ‖z-w‖ := by linarith
  have wp : 0 < -w.im := by linarith
  rw [bersKernel,norm_inv,norm_pow,← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [pow_succ,mul_comm (-w.im)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Teichmuller.Gardiner
end
