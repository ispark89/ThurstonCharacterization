/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.QCTensor
public import Foundations.Quasiconformal.Tensor.BeltramiTests

@[expose] public section
open Surface Surface.FiniteType
/-! # Extending an affine Beltrami coefficient to the sphere

The affine chart omits a single point. Each finite parameter meets this
point on a null set, so pullback of the planar coefficient determines a
compatible tensor. The resulting operator is complex linear and contractive.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere OnePoint ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami

private def domain (p : Param Y) := p.U ∩ p.f ⁻¹' south.source
private def coord (p : Param Y) := south ∘ p.f

private theorem domain_open (p : Param Y) : IsOpen (domain p) :=
  p.hol.continuousOn.isOpen_inter_preimage p.op south.open_source

private theorem domain_full (p : Param Y) : ∀ᵐ z : ℂ, z ∈ p.U → z ∈ domain p := by
  filter_upwards [compl_mem_ae_iff.mpr ((p.fin OnePoint.infty).measure_zero volume)] with z hz zu
  exact ⟨zu,by rw [south_source]; exact fun ne => hz ⟨zu,ne⟩⟩

private theorem coord_hol (p : Param Y) : DifferentiableOn ℂ (coord p) (domain p) := by
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  intro z hz
  exact (mdifferentiableAt_iff_differentiableAt.mp
    ((ds.mdifferentiableAt hz.2).comp z (p.hol.mdifferentiableAt (p.op.mem_nhds hz.1)))).differentiableWithinAt

private theorem coord_preserves (p : Param Y) {P : ℂ → Prop} (h : ∀ᵐ z : ℂ, P z) :
    ∀ᵐ z : ℂ, z ∈ domain p → P (coord p z) := by
  have fin (x : ℂ) : (domain p ∩ coord p ⁻¹' {x}).Finite := by
    apply (p.fin (x : Y)).subset
    rintro z ⟨zd,hz⟩
    exact ⟨zd.1,(south.left_inv zd.2).symm.trans (congrArg OnePoint.some (show coord p z = x from hz))⟩
  filter_upwards [regular_ae (domain_open p) (coord_hol p) fin,
    ae_preimage_on_regular (coord p) (ae_iff.mp h)] with z reg good hz
  exact not_not.mp (good ⟨_,((coord_hol p).analyticAt ((domain_open p).mem_nhds hz)).hasStrictDerivAt,reg hz⟩)

private theorem coord_meas (p : Param Y) : Measurable ((domain p).indicator (coord p)) := by
  have op := domain_open p
  apply measurable_of_isOpen
  intro U u
  have m := ((coord_hol p).continuousOn.isOpen_inter_preimage op u).measurableSet
  by_cases h : (0 : ℂ) ∈ U
  · rw [show (domain p).indicator (coord p) ⁻¹' U = (domain p ∩ coord p ⁻¹' U) ∪ (domain p)ᶜ by
       ext z
       by_cases hz : z ∈ domain p <;> simp [hz,h]]
    exact m.union op.measurableSet.compl
  rw [show (domain p).indicator (coord p) ⁻¹' U = domain p ∩ coord p ⁻¹' U by
       ext z
       by_cases hz : z ∈ domain p <;> simp [hz,h]]
  exact m

private def value (p : Param Y) (μ : Coeff) : ℂ → ℂ :=
  (domain p).indicator (fun z => μ ((domain p).indicator (coord p) z) *
    conj (deriv (coord p) z) / deriv (coord p) z)

private theorem value_on (p : Param Y) (μ : Coeff) {z : ℂ} (hz : z ∈ domain p) :
    value p μ z = μ (coord p z) * conj (deriv (coord p) z) / deriv (coord p) z := by
  simp [value,hz]

private theorem value_bound (p : Param Y) (μ : Coeff) : ∀ᵐ z, ‖value p μ z‖ ≤ ‖μ‖ := by
  filter_upwards [coord_preserves p (ae_bound μ)] with z hz
  by_cases h : z ∈ domain p
  · rw [value_on p μ h,norm_div,norm_mul,Complex.norm_conj,mul_div_assoc]
    by_cases d : deriv (coord p) z = 0
    · simp [d]
    rw [div_self (norm_ne_zero_iff.mpr d),mul_one]
    exact hz h
  simp [value,h]

private theorem value_mem (p : Param Y) (μ : Coeff) : MemLp (value p μ) ⊤ volume := by
  have m := (Lp.stronglyMeasurable μ).measurable.comp (coord_meas p)
  have d := measurable_deriv (coord p)
  apply memLp_top_of_bound _ ‖μ‖ (value_bound p μ)
  exact ((((m.mul (Complex.continuous_conj.measurable.comp d)).div d).indicator
    (domain_open p).measurableSet).aestronglyMeasurable)


private def readout (μ : Coeff) (p : Param Y) : Planar := (value_mem p μ).toLp _

private theorem readout_eq (μ : Coeff) (p : Param Y) :
    ⇑(readout μ p) =ᵐ[volume] value p μ := (value_mem p μ).coeFn_toLp

private theorem readout_bound (μ : Coeff) (p : Param Y) : ‖readout μ p‖ ≤ ‖μ‖ := by
  apply Lp.norm_le_of_ae_bound_top (norm_nonneg _)
  filter_upwards [readout_eq μ p,value_bound p μ] with z e b
  rwa [e]

private def extension : Coeff →ₗ[ℂ] Ambient Y where
  toFun μ := BoundedContinuousFunction.ofNormedAddCommGroup (readout μ)
    continuous_of_discreteTopology ‖μ‖ (readout_bound μ)
  map_add' μ ν := by
    apply BoundedContinuousFunction.ext
    intro p
    change readout (μ+ν) p = readout μ p + readout ν p
    apply Lp.ext
    filter_upwards [readout_eq (μ+ν) p, Lp.coeFn_add (readout μ p) (readout ν p),
      readout_eq μ p,readout_eq ν p,coord_preserves p (Lp.coeFn_add μ ν)]
      with z e a u v l
    rw [e,a,Pi.add_apply,u,v]
    by_cases hz : z ∈ domain p
    · rw [value_on p _ hz,value_on p μ hz,value_on p ν hz,l hz,Pi.add_apply,add_mul,add_div]
    simp [value,hz]
  map_smul' c μ := by
    apply BoundedContinuousFunction.ext
    intro p
    change readout (c • μ) p = c • readout μ p
    apply Lp.ext
    filter_upwards [readout_eq (c • μ) p,Lp.coeFn_smul c (readout μ p),
      readout_eq μ p,coord_preserves p (Lp.coeFn_smul c μ)] with z e a u l
    rw [e,a,Pi.smul_apply,u]
    by_cases hz : z ∈ domain p
    · rw [value_on p _ hz,value_on p μ hz,l hz,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        mul_assoc,mul_div_assoc]
    simp [value,hz]

private theorem extension_bound (μ : Coeff) : ‖extension μ‖ ≤ ‖μ‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (readout_bound μ)

private theorem extension_compatible (μ : Coeff) : Compatible (extension μ) := by
  refine ⟨fun p => ?_,?_⟩
  · filter_upwards [readout_eq μ p] with z e h
    exact e.trans (indicator_of_notMem (show z ∉ domain p from fun d => h d.1) _)
  intro p q D op sub h dh range comp
  have fin (x : ℂ) : (D ∩ h ⁻¹' {x}).Finite := by
    apply (p.fin (q.f x)).subset
    rintro z ⟨hz,he⟩
    exact ⟨sub hz,(comp hz).trans (congrArg q.f (show h z = x from he))⟩
  filter_upwards [domain_full p,readout_eq μ p,regular_ae op dh fin,
    ae_preimage_on_regular h (ae_iff.mp (readout_eq μ q))] with z good e reg pull hz
  have d := (dh.analyticAt (op.mem_nhds hz)).hasStrictDerivAt
  have eq' := not_not.mp (pull ⟨_,d,reg hz⟩)
  have zp := good (sub hz)
  have zq : h z ∈ domain q :=
    ⟨range hz, show q.f (h z) ∈ south.source by
      rw [← show p.f z = q.f (h z) from comp hz]; exact zp.2⟩
  have eh : coord p =ᶠ[𝓝 z] coord q ∘ h := by
    filter_upwards [op.eventually_mem hz] with w hw using congrArg south (comp hw)
  change readout μ p z = readout μ q (h z) * _ / _
  rw [e,eq',value_on p _ zp,value_on q _ zq,eh.deriv_eq,eh.self_of_nhds,
    deriv_comp z ((coord_hol q).differentiableAt ((domain_open q).mem_nhds zq))
      d.hasDerivAt.differentiableAt,Function.comp_apply,map_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


private theorem extension_restrict (μ : Coeff) :
    extension μ (localParam ((0 : ℂ) : Y)) = μ := by
  let p := localParam ((0 : ℂ) : Y)
  have e : p.f = south.symm := by simp only [p,localParam,chart_coe]
  have g : coord p = id := by ext z; simp [coord,e]
  have m (z : ℂ) : z ∈ domain p := by
    have h : (z : Y) ∈ south.source := by rw [south_source]; exact OnePoint.coe_ne_infty z
    constructor
    · simp only [p,localParam,chart_coe]
      simpa only [south_coe] using south.map_source h
    · exact show p.f z ∈ south.source by rwa [e,south_symm]
  apply Lp.ext
  filter_upwards [readout_eq μ p] with z hz
  change readout μ p z = μ z
  rw [hz,value_on p _ (m z),g]
  simp

/-- Extension from the finite chart is a norm-one linear right inverse
of the restriction operator, and its image consists of compatible tensors. -/
theorem affine_extension :
    ∃ L : Coeff →L[ℂ] Ambient Y, (∀ μ, Compatible (L μ)) ∧
      (∀ μ, ‖L μ‖ ≤ ‖μ‖) ∧ ∀ μ, (L μ) (localParam ((0 : ℂ) : Y)) = μ :=
  ⟨extension.mkContinuous 1 (fun μ => by rw [one_mul]; exact extension_bound μ),
    extension_compatible,extension_bound,extension_restrict⟩

end Quasiconformal.Tensor
end

