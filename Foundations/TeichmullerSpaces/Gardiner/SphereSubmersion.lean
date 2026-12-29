/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.AnalyticExtremality
public import Foundations.Quasiconformal.Beltrami.SmoothDirections
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology Function
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner
open Surface.SphereQuadratic Surface.Beltrami
open Quasiconformal.AhlforsBers (actualSolution actualSolution_analytic actualSolution_fderiv_zero_apply)
variable {P E : Set Y}

abbrev fields (E : Set Y) := Submodule.span ℂ {μ : Coeff | SmoothAway E μ}

theorem smooth_detect (hp : P.Finite) (fe : E.Finite) (q : Q P)
    (h : ∀ v : fields E, sphereTest v.val q = 0) : q = 0 := by
  let T := (fun z : ℂ => (z : Y)) ⁻¹' E
  have ft : T.Finite := fe.preimage (OnePoint.coe_injective.injOn)
  have annih (v : fields E) : (∫ z : ℂ, v.val z * coeff q z) = 0 := by
    have eq (u : fields E) : (∫ z : ℂ, u.val z * coeff q z).re = 0 := by
      have it : Integrable (fun z => u.val z * coeff q z) := (coeff_integrable hp q).mul_of_top_right (Lp.memLp u.val)
      have re : (∫ z : ℂ, (u.val z * coeff q z).re) = (∫ z : ℂ, u.val z * coeff q z).re := integral_re it
      rw [← re]
      have a := h u
      simp only [sphereTest,test,one_mul] at a
      linarith
    have a := eq (Complex.I • v)
    have b : (∫ z : ℂ, (Complex.I • v : fields E).val z * coeff q z) =
        Complex.I * ∫ z : ℂ, v.val z * coeff q z := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul Complex.I v.val] with z hz
      change (Complex.I • v.val : Coeff) z * _ = _
      rw [hz]; change Complex.I * v.val z * _ = _; rw [mul_assoc]
    rw [b,Complex.I_mul_re] at a
    exact Complex.ext (eq v) (by simpa using a)
  have ae : ∀ᵐ z : ℂ, z ∈ Tᶜ → coeff q z = 0 := by
    apply ft.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((coeff_integrable hp q).locallyIntegrable.locallyIntegrableOn _)
    intro g dg cg sg
    let f (z : ℂ) := (g z : ℂ)
    have df : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f := Complex.ofRealCLM.contDiff.comp dg
    have cf : HasCompactSupport f := cg.comp_left (g := Complex.ofReal) (by simp)
    have m := df.continuous.memLp_top_of_hasCompactSupport cf (volume : Measure ℂ)
    have sm : SmoothAway E (m.toLp f) := by
      refine ⟨f,df,cf,fun z hz => ?_,m.coeFn_toLp⟩
      have out : z ∉ tsupport g := fun a => sg a hz
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with w hw
      simp [f,hw]
    rw [← annih ⟨m.toLp f,Submodule.subset_span sm⟩]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with z hz
    exact Complex.real_smul.trans (congrArg (· * coeff q z) hz.symm)
  have away : ∀ᵐ z : ℂ, z ∉ T := ae_iff.mpr (by simpa using ft.measure_zero volume)
  by_contra ne
  have nz := eventually_cofinite.mp (coeff_regular_of_ne hp q (fun e => ne (Subtype.ext e)))
  have reg : ∀ᵐ z : ℂ, AnalyticAt ℂ (coeff q) z ∧ coeff q z ≠ 0 :=
    ae_iff.mpr (nz.measure_zero _)
  obtain ⟨z,hz,a,b⟩ := (reg.and (ae.and away)).exists
  exact hz.2 (a b)


section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
/-- Every real functional on the dual of V is evaluation at a differential. -/
private theorem eval_linear (f : (V →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ q : V, ∀ l : V →L[ℝ] ℝ, f l = l q := by
  let G : Module.Dual ℝ (Module.Dual ℝ V) :=
    f.toLinearMap.comp (LinearMap.toContinuousLinearMap :
      (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap
  obtain ⟨q,hq⟩ := (Module.evalEquiv ℝ V).surjective G
  refine ⟨q,fun l => ?_⟩
  have a := congrArg (fun g : Module.Dual ℝ (Module.Dual ℝ V) => g l.toLinearMap) hq
  exact a.symm


private theorem onto_tests {W : Type} [AddCommGroup W] [Module ℝ W]
    (D : W →ₗ[ℝ] (V →L[ℝ] ℝ)) (detect : ∀ q, (∀ w, D w q = 0) → q = 0) :
    Surjective D := by
  intro v
  by_contra h
  have hn : v ∉ LinearMap.range D := h
  obtain ⟨f,u,sep,hu⟩ := geometric_hahn_banach_closed_point
    (LinearMap.range D).convex (LinearMap.range D).isClosed_of_finiteDimensional hn
  obtain ⟨q,hq⟩ := eval_linear f
  have up : 0 < u := by simpa using sep 0 (Submodule.zero_mem _)
  have z : q = 0 := by
    apply detect
    intro w
    by_contra n
    have s := sep (D ((u / D w q) • w)) (LinearMap.mem_range_self _ _)
    rw [hq,map_smul] at s
    change u / D w q * D w q < u at s
    rw [div_mul_cancel₀ _ n] at s
    exact (lt_irrefl _ s)
  rw [hq,z,map_zero] at hu
  linarith
end

theorem smooth_realize (hp : P.Finite) (fe : E.Finite) (L : Q P →ₗ[ℂ] ℂ) :
    ∃ v : fields E, ∀ q : Q P, (∫ z : ℂ, v.val z * coeff q z) = L q := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  let := NormedSpace.restrictScalars ℝ ℂ (Q P)
  let : FiniteDimensional ℂ (Q P) := sphereFiniteDimensionalComplex
  let : FiniteDimensional ℝ (Q P) := Module.Finite.trans ℂ (Q P)
  let D := (spherePairing hp).eval.comp ((fields E).subtype.restrictScalars ℝ)
  let G := (Complex.reCLM.toLinearMap.comp (L.restrictScalars ℝ)).toContinuousLinearMap
  obtain ⟨v,hv⟩ := onto_tests D (smooth_detect hp fe) ((2:ℝ) • G)
  have re (q : Q P) : (∫ z : ℂ, v.val z * coeff q z).re = (L q).re := by
    have it : Integrable (fun z => v.val z * coeff q z) :=
      (coeff_integrable hp q).mul_of_top_right (Lp.memLp v.val)
    have a : (∫ z : ℂ, (v.val z * coeff q z).re) = (∫ z : ℂ, v.val z * coeff q z).re :=
      integral_re it
    have b : sphereTest v.val q = 2 * (L q).re := DFunLike.congr_fun hv q
    simp only [sphereTest,test,one_mul,a] at b
    linarith
  refine ⟨v,fun q => Complex.ext (re q) ?_⟩
  have a := re (Complex.I • q)
  have i : (∫ z : ℂ, v.val z * coeff (Complex.I • q) z) =
      Complex.I * ∫ z : ℂ, v.val z * coeff q z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [coeff_smul]; ring
  rw [i,map_smul,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_re] at a
  exact neg_injective a


open Polynomial
variable {ι : Type} [Fintype ι]

theorem smooth_velocity_onto (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (fe : E.Finite) (w : ι → ℂ) (inj : Injective w)
    (hw : ∀ i, w i ∈ nodes hp) (w0 : ∀ i, w i ≠ 0) (w1 : ∀ i, w i ≠ 1)
    (b : ι → ℂ) : ∃ v : fields E, ∀ i, rayVelocity v.val (w i) = b i := by
  classical
  let q (i : ι) := kernelDifferential hp hi h0 h1 (hw i) (w0 i) (w1 i)
  have diag (i : ι) : (q i).val.eval (w i) ≠ 0 := by
    change (kernelNumerator hp (w i)).eval (w i) ≠ 0
    simp only [kernelNumerator,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
    refine mul_ne_zero (mul_ne_zero (w0 i) (sub_ne_zero.mpr (w1 i)))
      (Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_)
    exact (Finset.mem_erase.mp ha).1.symm
  have off (i j : ι) (ne : i ≠ j) : (q i).val.eval (w j) = 0 := by
    change (kernelNumerator hp (w i)).eval (w j) = 0
    simp only [kernelNumerator,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
    have m : w j ∈ kernelNodes hp (w i) :=
      Finset.mem_erase.mpr ⟨inj.ne ne.symm,Finset.mem_erase.mpr
        ⟨w1 j,Finset.mem_erase.mpr ⟨w0 j,hw j⟩⟩⟩
    rw [Finset.prod_eq_zero m (sub_self _),mul_zero]
  let c (i : ι) := -(Real.pi:ℂ) * b i / (q i).val.eval (w i)
  let L : Q P →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∑ i, c i * p.val.eval (w i)
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a p
        simp only [Submodule.coe_smul_of_tower,eval_smul,smul_eq_mul,
          RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  obtain ⟨v,ev⟩ := smooth_realize hp fe L
  refine ⟨v,fun i => ?_⟩
  have s : L (q i) = -(Real.pi:ℂ) * b i := by
    change ∑ j, c j * (q i).val.eval (w j) = _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ h => by rw [off i j h.symm,mul_zero])]
    exact div_mul_cancel₀ _ (diag i)
  have a : (∫ z : ℂ, v.val z * normalizedKernel (w i) z) = L (q i) := by
    rw [← ev]
    exact integral_congr_ae ((kernel_coeff hp hi h0 h1 (hw i) (w0 i) (w1 i)).mono
      fun z h => congrArg (v.val z * ·) h.symm)
  rw [rayVelocity,a,s]
  have pn : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp


def position (w : ι → ℂ) (μ : Coeff) (i : ι) := actualSolution μ (w i)

def positionD (w : ι → ℂ) : Coeff →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => fderiv ℂ (fun μ => actualSolution μ (w i)) 0

omit [Fintype ι] in
theorem positionD_apply (w : ι → ℂ) (μ : Coeff) (i : ι) :
    positionD w μ i = rayVelocity μ (w i) :=
  actualSolution_fderiv_zero_apply _ _

omit [Fintype ι] in
theorem position_strict (w : ι → ℂ) : HasStrictFDerivAt (position w) (positionD w) 0 := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  exact (actualSolution_analytic 0 (by simp) (w i)).hasStrictFDerivAt

theorem normalized_submersion (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (fe : E.Finite) (w : ι → ℂ) (inj : Injective w)
    (hw : ∀ i, w i ∈ nodes hp) (w0 : ∀ i, w i ≠ 0) (w1 : ∀ i, w i ≠ 1) :
    ∃ L : fields E →L[ℂ] (ι → ℂ),
      HasStrictFDerivAt (fun v : fields E => position w v.val) L 0 ∧ Surjective L := by
  refine ⟨(positionD w).comp (fields E).subtypeL,
    (position_strict w).comp (0 : fields E) (fields E).subtypeL.hasStrictFDerivAt,?_⟩
  intro b
  obtain ⟨v,h⟩ := smooth_velocity_onto hp hi h0 h1 fe w inj hw w0 w1 b
  exact ⟨v,funext fun i => (positionD_apply w v.val i).trans (h i)⟩


def moment (hp : P.Finite) (v : Coeff) : Q P →ₗ[ℂ] ℂ where
  toFun q := 2 * ∫ z : ℂ, v z * coeff q z
  map_add' := by
    intro q r
    have it (u : Q P) : Integrable (fun z => v z * coeff u z) :=
      (coeff_integrable hp u).mul_of_top_right (Lp.memLp v)
    simp only [coeff_add,mul_add,integral_add (it q) (it r)]
  map_smul' := by
    intro c q
    simp only [coeff_smul,RingHom.id_apply,smul_eq_mul]
    simp_rw [mul_left_comm (v _) c]
    rw [integral_const_mul]
    ring

theorem normalized_cotangent (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (w : ι → ℂ) (inj : Injective w)
    (hw : ∀ i, w i ∈ nodes hp) (w0 : ∀ i, w i ≠ 0) (w1 : ∀ i, w i ≠ 1)
    (card : Fintype.card ι = P.ncard - 3) :
    letI := sphereNormedGroup hp
    letI := sphereNormedSpace hp
    ∃ e : (ι → ℂ) ≃L[ℂ] (Q P →L[ℂ] ℂ), ∀ v : Coeff, ∀ q : Q P,
      (e (positionD w v) q).re = 2 * test q v 1 := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  let : FiniteDimensional ℂ (Q P) := sphereFiniteDimensionalComplex
  let k (i : ι) := kernelDifferential hp hi h0 h1 (hw i) (w0 i) (w1 i)
  let J : (Q P →ₗ[ℂ] ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun l i => -(1/(Real.pi:ℂ)) * (l (k i) / 2)
      map_add' := by intros; funext; simp; ring
      map_smul' := by intros; funext; simp; ring }
  have act (v : Coeff) : J (moment hp v) = positionD w v := by
    funext i
    rw [positionD_apply,rayVelocity]
    change _ * (2 * (∫ z : ℂ, v z * coeff (k i) z) / 2) = _
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    congr 1
    exact integral_congr_ae ((kernel_coeff hp hi h0 h1 (hw i) (w0 i) (w1 i)).mono
      fun z a => congrArg (v z * ·) a)
  have onto : Surjective J := by
    intro b
    obtain ⟨v,h⟩ := smooth_velocity_onto hp hi h0 h1 (finite_empty : (∅ : Set Y).Finite)
      w inj hw w0 w1 b
    exact ⟨moment hp v.val,(act _).trans (funext fun i =>
      (positionD_apply w v.val i).trans (h i))⟩

  have rank : Module.finrank ℂ (Q P →ₗ[ℂ] ℂ) = Module.finrank ℂ (ι → ℂ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one,
      (degreeLTEquiv ℂ (P.ncard-3)).finrank_eq,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_fin,card]
  have bij : Bijective J :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto,onto⟩
  let e := (LinearEquiv.ofBijective J bij).symm.trans LinearMap.toContinuousLinearMap
  refine ⟨e.toContinuousLinearEquiv,fun v q => ?_⟩
  rw [← act]
  have eq : e (J (moment hp v)) = (moment hp v).toContinuousLinearMap :=
    congrArg LinearMap.toContinuousLinearMap
      ((LinearEquiv.ofBijective J bij).symm_apply_apply (moment hp v))
  change (e (J (moment hp v)) q).re = _
  rw [eq]
  have it : Integrable (fun z => v z * coeff q z) :=
    (coeff_integrable hp q).mul_of_top_right (Lp.memLp v)
  have r : (∫ z : ℂ, (v z * coeff q z).re) = (∫ z : ℂ, v z * coeff q z).re := integral_re it
  change (2 * ∫ z : ℂ, v z * coeff q z).re = _
  simp only [test,one_mul,r]
  simp [Complex.mul_re]

end Teichmuller.Gardiner
end
