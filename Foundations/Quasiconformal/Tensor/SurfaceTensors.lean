/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceBeltrami
public import Foundations.Quasiconformal.Beltrami.BeltramiNull
public import Foundations.Quasiconformal.Beltrami.BeltramiCoeff

@[expose] public section
open Surface Surface.FiniteType
/-! # The complex subspace of compatible Beltrami tensors -/

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor

/-- On the regular locus a holomorphic change of parameter preserves
a.e. identities under precomposition. At a critical point the tensor
factor is zero, so no information on the image of this point is needed. -/
private theorem pull_ae_on_regular {D : Set ℂ} (op : IsOpen D) {h : ℂ → ℂ}
    (dh : DifferentiableOn ℂ h D) {p : ℂ → Prop} (hp : ∀ᵐ z : ℂ, p z) :
    ∀ᵐ z : ℂ, z ∈ D → deriv h z ≠ 0 → p (h z) := by
  filter_upwards [Surface.Beltrami.ae_preimage_on_regular h (ae_iff.mp hp)]
    with z hz dz nz
  exact not_not.mp (hz ⟨_,(dh.analyticAt (op.mem_nhds dz)).hasStrictDerivAt,nz⟩)

/-- Compatible tensors form a complex subspace of the bounded product.
The equations are identities of L∞ classes, not pointwise identities. -/
def tensors (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] : Submodule ℂ (Ambient X) where
  carrier := {a | Compatible a}
  zero_mem' := by
    have e (p : Param X) : ∀ᵐ z : ℂ, (0 : Ambient X) p z = 0 := Lp.coeFn_zero ℂ ⊤ volume
    constructor
    · exact fun p => (e p).mono fun _ hz _ => hz
    intro p q D od _ h dh _ _
    filter_upwards [e p,pull_ae_on_regular od dh (e q)] with z hz v dz
    by_cases n : deriv h z = 0
    · simp only [n,hz,div_zero]
    rw [hz,v dz n,zero_mul,zero_div]
  add_mem' := by
    intro a b ha hb
    change Compatible a at ha
    change Compatible b at hb
    have e (p : Param X) : ∀ᵐ z : ℂ, (a+b) p z = a p z + b p z := Lp.coeFn_add (a p) (b p)
    constructor
    · intro p
      filter_upwards [e p,ha.1 p,hb.1 p] with z hz az bz nz
      rw [hz,az nz,bz nz,add_zero]
    intro p q D od sub h dh mh eq
    filter_upwards [e p,pull_ae_on_regular od dh (e q),ha.2 p q D od sub h dh mh eq,
      hb.2 p q D od sub h dh mh eq] with z hz v az bz dz
    rw [hz,az dz,bz dz]
    by_cases n : deriv h z = 0
    · simp only [n,div_zero,add_zero]
    rw [v dz n,add_mul,add_div]
  smul_mem' := by
    intro c a ha
    change Compatible a at ha
    have e (p : Param X) : ∀ᵐ z : ℂ, (c • a) p z = c * a p z := Lp.coeFn_smul c (a p)
    constructor
    · intro p
      filter_upwards [e p,ha.1 p] with z hz az nz
      rw [hz,az nz,mul_zero]
    intro p q D od sub h dh mh eq
    filter_upwards [e p,pull_ae_on_regular od dh (e q),ha.2 p q D od sub h dh mh eq]
      with z hz v az dz
    rw [hz,az dz]
    by_cases n : deriv h z = 0
    · simp only [n,div_zero,mul_zero]
    rw [v dz n,← mul_div_assoc,← mul_assoc]

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem mem_tensors {a : Ambient X} : a ∈ tensors X ↔ Compatible a := Iff.rfl

/-- Uniform essential bounds give almost-everywhere convergence in a
fixed coordinate. The exceptional set need not work for all coordinates. -/
private theorem convergence {a : ℕ → Ambient X} {b : Ambient X} (ha : Tendsto a atTop (𝓝 b))
    (p : Param X) : ∀ᵐ z : ℂ, Tendsto (fun n => a n p z) atTop (𝓝 (b p z)) := by
  have ev : ∀ᵐ z : ℂ, ∀ n, ‖a n p z - b p z‖ ≤ ‖a n - b‖ := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [Lp.coeFn_sub (a n p) (b p), Surface.Beltrami.ae_bound ((a n - b) p)] with z hz h
    change (a n p - b p) z = a n p z - b p z at hz
    rw [← hz]
    exact h.trans ((a n - b).norm_coe_le_norm _)
  filter_upwards [ev] with z hz
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_iff_norm_sub_tendsto_zero.mp ha) (fun _ => norm_nonneg _) hz)

/-- Overlap identities survive convergence in the bounded product. -/
theorem tensors_closed (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    IsClosed (tensors X : Set (Ambient X)) := by
  apply IsSeqClosed.isClosed
  intro a b ha hab
  have ca (n : ℕ) : Compatible (a n) := ha n
  constructor
  · intro p
    filter_upwards [convergence hab p,ae_all_iff.mpr (fun n => (ca n).1 p)] with z hz h out
    exact tendsto_nhds_unique hz (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n out).symm))
  intro p q D od sub h dh mh eq
  filter_upwards [convergence hab p,pull_ae_on_regular od dh (convergence hab q),
    ae_all_iff.mpr (fun n => (ca n).2 p q D od sub h dh mh eq)] with z az v hz dz
  apply tendsto_nhds_unique az
  by_cases n : deriv h z = 0
  · simp only [n,div_zero] at hz ⊢
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hz i dz).symm)
  exact ((v dz n).mul_const _ |>.div_const _).congr' (Eventually.of_forall fun i => (hz i dz).symm)

instance tensors_complete : CompleteSpace (tensors X) := by
  let : IsClosed (tensors X : Set (Ambient X)) := tensors_closed X
  exact IsClosed.completeSpace_coe

/-- Include the coefficient ball in the compatible Banach subspace. -/
def asTensor (μ : Ball X) : tensors X := ⟨μ.val,μ.property.1⟩

/-- Extension off the open ball by zero, used only to express derivatives
of a function whose natural domain is the open ball. -/
def asBall (a : tensors X) : Ball X :=
  if h : ‖a‖ < 1 then ⟨a.val,a.property,h⟩ else
    ⟨0,(tensors X).zero_mem,by simp⟩

@[simp] theorem asBall_val {a : tensors X} (ha : ‖a‖ < 1) : (asBall a).val = a.val := by
  rw [asBall,dite_eq_left ha]

@[simp] theorem asBall_asTensor (μ : Ball X) : asBall (asTensor μ) = μ := by
  rw [asBall,dite_eq_left (show ‖asTensor μ‖ < 1 from μ.property.2)]
  rfl

theorem asBall_germ (μ : Ball X) :
    (fun a : tensors X => (asBall a).val) =ᶠ[𝓝 (asTensor μ)] (tensors X).subtypeL := by
  have near : ∀ᶠ a in 𝓝 (asTensor μ), ‖a‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖asTensor μ‖ < 1 from μ.property.2))
  filter_upwards [near] with a ha
  rw [asBall,dite_eq_left (show ‖a‖ < 1 from ha)]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A derivative taken in the ambient product is automatically compatible
because each difference quotient is a tensor and the subspace is closed. -/
theorem differentiable_asTensor {m : E → Ball X} {t : E}
    (hm : DifferentiableAt ℂ (fun s => (m s).val) t) :
    DifferentiableAt ℂ (asTensor ∘ m) t := by
  let f := fun s => (m s).val
  let L := fderiv ℂ f t
  have hf : HasFDerivAt f L t := hm.hasFDerivAt
  have inT (v : E) : L v ∈ tensors X := by
    let a (z : ℂ) := t + z • v
    have ha : HasDerivAt a v 0 := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add t
    have hf' : HasFDerivAt f L (a 0) := by simpa only [a,zero_smul,add_zero] using hf
    apply (tensors_closed X).mem_of_tendsto (hf'.comp_hasDerivAt 0 ha).tendsto_slope_zero
    exact Eventually.of_forall fun z => (tensors X).smul_mem z⁻¹
      ((tensors X).sub_mem (asTensor (m (a (0+z)))).property (asTensor (m (a 0))).property)
  have d : HasFDerivAt (asTensor ∘ m) (L.codRestrict (tensors X) inT) t := by
    have tL := hasFDerivAt_iff_tendsto.mp hf
    exact hasFDerivAt_iff_tendsto.mpr tL
  exact d.differentiableAt

end Quasiconformal.Tensor
end
