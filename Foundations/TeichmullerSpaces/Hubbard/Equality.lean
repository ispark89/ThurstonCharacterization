/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.AffineStretch
public import Foundations.Quasiconformal.Tensor.StrebelTensor
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
/-! # Equality in the horizontal length–area estimate

Hubbard, §5.3, following (5.3.14). The operator norm must be attained
in the horizontal direction. The normalization of the horizontal length
is a separate hypothesis, needed only for the final unitary factor.
-/

open Complex Set MeasureTheory Filter Surface.Beltrami Surface.Weyl
open scoped ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard
open Extremal

variable {T : ℂ →L[ℝ] ℂ} {K : ℝ}

theorem det_eq_jac (T : ℂ →L[ℝ] ℂ) : T.det = jac T := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, jac]
  ring

/-- A maximizing horizontal vector has image orthogonal to the image
of the vertical vector. Test the norm bound on the first row of the
Gram matrix. -/
theorem horizontal_orthogonal (h : ‖T‖ = ‖T 1‖) :
    (conj (T 1) * T I).re = 0 := by
  by_cases zero : T 1 = 0
  · simp [zero]
  let a := ‖T 1‖ ^ 2
  let b := (conj (T 1) * T I).re
  have prod (r s : ℝ) :
      2*r*s*b + s^2 * ‖T I‖^2 ≤ a * s^2 := by
    let x := r • (1 : ℂ) + s • I
    have bd := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
    rw [h,mul_pow] at bd
    have nx : ‖x‖^2 = r^2 + s^2 := by
      rw [← normSq_eq_norm_sq]
      simp [x,Complex.real_smul,normSq_apply,sq]
    have nt : ‖T x‖^2 = a*r^2 + 2*r*s*b + s^2 * ‖T I‖^2 := by
      unfold x
      rw [map_add,map_smul,map_smul]
      simp [a,b,Complex.real_smul,← normSq_eq_norm_sq,normSq_apply]
      ring
    rw [nx, nt] at bd
    change _ ≤ a * _ at bd
    linarith
  by_contra hn
  have pos : 0 < a := pow_pos (norm_pos_iff.mpr zero) _
  have hb : 0 < b^2 := sq_pos_of_ne_zero hn
  linarith [prod a b, mul_pos pos hb, mul_nonneg hb.le (sq_nonneg ‖T I‖)]

/-- The sharp Jacobian estimate determines the missing column of the
derivative, including its sign. -/
theorem vertical_eq (pos : 0 < K) (h : ‖T‖ = ‖T 1‖) (j : ‖T‖^2 = K * jac T) :
    T I = T 1 * (1 / K : ℝ) * I := by
  by_cases zero : T 1 = 0
  · have t : T = 0 := norm_eq_zero.mp (by rw [h,zero,norm_zero])
    simp [t]
  apply mul_left_cancel₀ (show conj (T 1) ≠ 0 by simpa using zero)
  rw [← mul_assoc,← mul_assoc, mul_comm (conj (T 1)) (T 1), Complex.mul_conj, normSq_eq_norm_sq]
  rw [← ofReal_mul]
  apply Complex.ext
  · rw [horizontal_orthogonal h,mul_I_re,ofReal_im,neg_zero]
  · rw [mul_I_im,ofReal_re,← h,j]
    change jac T = _
    field_simp

/-- Equality at a horizontal maximum gives the diagonal stretch followed
by multiplication by a complex number. This includes the zero map. -/
theorem horizontal_stretch (pos : 0 < K) (h : ‖T‖ = ‖T 1‖) (j : ‖T‖^2 = K * jac T)
    (z : ℂ) : T z = T 1 * stretch 1 (1 / K) z := by
  have e : z = z.re • (1 : ℂ) + z.im • I := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,re_add_im]
  calc
    T z = T (z.re • (1 : ℂ) + z.im • I) := congrArg T e
    _ = _ := by
      rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul,
        vertical_eq pos h j, stretch_apply,one_mul,ofReal_mul]
      push_cast
      ring

theorem horizontal_stretch_det (pos : 0 < K) (h : ‖T‖ = ‖T 1‖) (j : ‖T‖^2 = K * T.det)
    (z : ℂ) : T z = T 1 * stretch 1 (1 / K) z :=
  horizontal_stretch pos h (by rwa [← det_eq_jac]) z

/-- In natural coordinates the Beltrami coefficient has positive real
direction for horizontal expansion. -/
theorem horizontal_equation (pos : 0 < K) (h : ‖T‖ = ‖T 1‖) (j : ‖T‖^2 = K * jac T) :
    dbar T = (((K-1)/(K+1) : ℝ) : ℂ) * dz T := by
  have k : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr pos.ne'
  have m : (K : ℂ)+1 ≠ 0 := by exact_mod_cast (show K+1 ≠ 0 by positivity)
  rw [dz,dbar,vertical_eq pos h j]
  push_cast
  field_simp
  ring_nf
  simp [I_sq]

theorem horizontal_ratio (pos : 0 < K) (h : ‖T‖ = ‖T 1‖) (j : ‖T‖^2 = K * jac T)
    (ne : T 1 ≠ 0) : dbar T / dz T = (((K-1)/(K+1) : ℝ) : ℂ) := by
  have eq := horizontal_equation pos h j
  have nz : dz T ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at eq
    unfold dbar at eq
    unfold dz at zero
    apply ne
    linear_combination eq + zero
  rw [eq,mul_div_cancel_right₀ _ nz]

/-- The three equalities delivered by the area argument give a rotation
and the exact horizontal Beltrami coefficient at the same point. -/
theorem normalized_equality (pos : 0 < K)
    (sharp : ‖T 1‖ = 1 ∧ ‖T‖ = 1 ∧ ‖T‖^2 = K * T.det) :
    (∀ z : ℂ, T z = T 1 * stretch 1 (1 / K) z) ∧
    dbar T / dz T = (((K-1)/(K+1) : ℝ) : ℂ) := by
  obtain ⟨a,b,j⟩ := sharp
  have h := b.trans a.symm
  have ne : T 1 ≠ 0 := norm_ne_zero_iff.mp (a ▸ one_ne_zero : ‖T 1‖ ≠ 0)
  exact ⟨horizontal_stretch_det pos h j, horizontal_ratio pos h (by rwa [← det_eq_jac]) ne⟩

private theorem stretch_equation (pos : 0 < K) :
    dbar (stretch 1 (1/K)) = (((K-1)/(K+1) : ℝ) : ℂ) * dz (stretch 1 (1/K)) := by
  have k : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr pos.ne'
  have m : (K : ℂ)+1 ≠ 0 := by exact_mod_cast (show K+1 ≠ 0 by positivity)
  simp [dz,dbar,stretch_apply]
  field_simp
  ring_nf
  simp [I_sq]

private theorem coeff_lt_one (pos : 0 < K) : ‖(((K-1)/(K+1) : ℝ) : ℂ)‖ < 1 := by
  rw [norm_real,Real.norm_eq_abs,abs_lt]
  have p : 0 < K + 1 := by positivity
  exact ⟨(lt_div_iff₀ p).mpr (by linarith), (div_lt_iff₀ p).mpr (by linarith)⟩

/-- The change of natural coordinates used to undo the stretch. -/
def stretchHomeo (pos : 0 < K) : ℂ ≃ₜ ℂ where
  toFun := stretch 1 (1/K)
  invFun := stretch 1 K
  left_inv z := by
    apply Complex.ext <;> simp [stretch_apply]
    field_simp
  right_inv z := by
    apply Complex.ext <;> simp [stretch_apply]
    field_simp
  continuous_toFun := (stretch _ _).continuous
  continuous_invFun := (stretch _ _).continuous

variable {D : Set ℂ} {f : ℂ → ℂ}

/-- A constant horizontal Beltrami coefficient can be integrated
by the explicit stretch, even for a noninjective admissible map. -/
theorem beltrami_stretch_factor (pos : 0 < K) (op : IsOpen D) (hf : Admissible D f)
    (eq : ∀ᵐ z : ℂ, z ∈ D → dbar (fderiv ℝ f z) =
      (((K-1)/(K+1) : ℝ) : ℂ) * dz (fderiv ℝ f z)) :
    DifferentiableOn ℂ (f ∘ (stretchHomeo pos).symm) (stretchHomeo pos '' D) := by
  let g := stretchHomeo pos
  have hg : Admissible D g := Admissible.smooth op (stretch _ _).contDiff
  have h : ∀ x ∈ D, DifferentiableAt ℂ (f ∘ g.symm) (g x) := by
    apply factor op hf hg g.injective.injOn (fun o _ => g.isOpenMap _ o)
      (by intro z _; simp) (μ := fun _ => (((K-1)/(K+1) : ℝ) : ℂ))
    filter_upwards [eq] with z e hz
    refine ⟨coeff_lt_one pos, e hz, ?_⟩
    have dzg : fderiv ℝ g z = stretch 1 (1/K) := (stretch 1 (1/K)).hasFDerivAt.fderiv
    rw [dzg]
    exact stretch_equation pos
  rintro _ ⟨x,hx,rfl⟩
  exact (h x hx).differentiableWithinAt

/-- Equality in the two differential inequalities implies holomorphy
after undoing the comparison stretch. This uses the planar Weyl
factorization theorem and requires no global integration of a tensor. -/
theorem horizontal_factor (pos : 0 < K) (op : IsOpen D) (hf : Admissible D f)
    (eq : ∀ᵐ z : ℂ, z ∈ D → ‖fderiv ℝ f z‖ = ‖fderiv ℝ f z 1‖ ∧
      ‖fderiv ℝ f z‖^2 = K * jac (fderiv ℝ f z)) :
    DifferentiableOn ℂ (f ∘ (stretchHomeo pos).symm) (stretchHomeo pos '' D) := by
  apply beltrami_stretch_factor pos op hf
  exact eq.mono fun _ e hz => horizontal_equation pos (e hz).1 (e hz).2

/-- On a connected natural-coordinate patch the pointwise rotations
cannot vary. The differential identities need hold only almost everywhere. -/
theorem horizontal_rigidity (pos : 0 < K) (op : IsOpen D) (conn : IsConnected D)
    (hf : Admissible D f)
    (eq : ∀ᵐ z : ℂ, z ∈ D → ‖fderiv ℝ f z‖ = ‖fderiv ℝ f z 1‖ ∧
      ‖fderiv ℝ f z‖^2 = K * jac (fderiv ℝ f z))
    (unit : ∀ᵐ z : ℂ, z ∈ D → ‖fderiv ℝ f z 1‖ = 1) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ D, f z = a * stretch 1 (1 / K) z + b := by
  let g := stretchHomeo pos
  let w := f ∘ g.symm
  let U := g '' D
  have ou : IsOpen U := g.isOpenMap _ op
  have cu : IsConnected U := conn.image g g.continuous.continuousOn
  have dw : DifferentiableOn ℂ w U := horizontal_factor pos op hf eq
  have dg : ∀ z, HasFDerivAt g (stretch 1 (1/K)) z := fun _ =>
    (stretch 1 (1/K)).hasFDerivAt
  have fact : w ∘ g = f := by ext z; simp [w]
  have derivative (z : ℂ) (hz : z ∈ D) : fderiv ℝ f z 1 = deriv w (g z) := by
    have hw := (dw.differentiableAt (ou.mem_nhds (mem_image_of_mem g hz))).hasDerivAt
    have e := (hw.complexToReal_fderiv.comp z (dg z)).fderiv
    rw [fact] at e
    rw [e]
    simp [stretch_apply]
  have m : (fun z => ‖deriv w (g z)‖) =ᵐ[volume.restrict D] (fun _ => (1 : ℝ)) := by
    apply (ae_restrict_iff' op.measurableSet).mpr
    filter_upwards [unit] with z h hz
    exact (congrArg norm (derivative z hz)).symm.trans (h hz)
  have de := dw.deriv ou
  have em := Measure.eqOn_open_of_ae_eq m op
    (de.continuousOn.norm.comp g.continuous.continuousOn (mapsTo_image g D)) continuousOn_const
  have eh : ∀ y ∈ U, ‖deriv w y‖ = 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact em hz
  obtain ⟨y,hy⟩ := cu.nonempty
  let a := deriv w y
  have hc : EqOn (deriv w) (fun _ => a) U := by
    apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm cu.isPreconnected ou de hy
    intro x hx
    exact (eh x hx).le.trans (eh y hy).ge
  have d : DifferentiableOn ℂ (fun z => a * z) U := by fun_prop
  obtain ⟨b,hb⟩ := ou.exists_eq_add_of_deriv_eq cu.isPreconnected dw d (by
    intro z hz
    rw [hc hz]
    simp)
  refine ⟨a,b,eh y hy,fun z hz => ?_⟩
  exact (congrFun fact z).symm.trans (hb (mem_image_of_mem g hz))

/-- Local affine conclusion, with the hypotheses in the order obtained
from the integral inequality for the speed, norm and Jacobian. -/
theorem normalized_rigidity (pos : 0 < K) (op : IsOpen D) (conn : IsConnected D)
    (hf : Admissible D f)
    (eq : ∀ᵐ z : ℂ, z ∈ D → ‖fderiv ℝ f z 1‖ = 1 ∧ ‖fderiv ℝ f z‖ = 1 ∧
      ‖fderiv ℝ f z‖^2 = K * jac (fderiv ℝ f z)) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ D, f z = a * stretch 1 (1 / K) z + b :=
  horizontal_rigidity pos op conn hf
    (eq.mono fun _ e hz => ⟨(e hz).2.1.trans (e hz).1.symm, (e hz).2.2⟩)
    (eq.mono fun _ e hz => (e hz).1)

open Quasiconformal.Tensor Surface.FiniteType
open scoped Manifold ContDiff

/-- The exact coefficient in an arbitrary parameter with natural
coordinate derivative d. The formula remains true when d is zero. -/
theorem horizontal_tensor (pos : 0 < K) (h : ‖T‖ = ‖T 1‖) (j : ‖T‖^2 = K * jac T)
    (d : ℂ) : dbar (T.comp (scale d)) =
      (((K-1)/(K+1) : ℝ) : ℂ) * conj (d^2) / (‖d^2‖ : ℂ) * dz (T.comp (scale d)) := by
  have app (x : ℂ) : (T.comp (scale d)) x = T (x * d) := rfl
  have split (x : ℂ) : T x = x.re * T 1 + x.im * T I := by
    have e : x = x.re • (1 : ℂ) + x.im • I := by
      rw [Complex.real_smul,Complex.real_smul,mul_one,re_add_im]
    calc
      T x = T (x.re • (1 : ℂ) + x.im • I) := congrArg T e
      _ = _ := by rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  have chain : dz (T.comp (scale d)) = dz T * d ∧
      dbar (T.comp (scale d)) = dbar T * conj d := by
    simp only [dz,dbar,app,one_mul,split d,split (I*d),I_mul_re,I_mul_im]
    constructor <;> apply Complex.ext <;> simp <;> ring
  rw [chain.1,chain.2,horizontal_equation pos h j]
  by_cases hd : d = 0
  · simp [hd]
  have hc : conj d ≠ 0 := by simpa using hd
  rw [norm_pow,← normSq_eq_norm_sq,← Complex.mul_conj,map_pow]
  field_simp

variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z] {P : Set X}

/-- The project uses negative horizontal coefficients for vertical
expansion. Reversing the differential exchanges the two directions. -/
def opposite (q : QuadraticDifferential P) : QuadraticDifferential P where
  coeff e z := -q.coeff e z
  zero_off e z h := by simp [q.zero_off e z h]
  analytic e z a b := (q.analytic e z a b).neg
  overlap e f x a b c := by rw [q.overlap e f x a b c, neg_mul]
  simple e a ha hp := by
    obtain ⟨u,hu,eu⟩ := q.simple e a ha hp
    refine ⟨-u,hu.neg,?_⟩
    filter_upwards [eu] with z h
    rw [mul_neg,h,Pi.neg_apply]
  integrable e := by simpa using q.integrable e

/-- A single tensor works for every comparison map attaining equality
in the horizontal directions of q. The hypothesis gives the real
differential in the source natural coordinate, in each parameter. -/
theorem horizontal_solutions (one : 1 ≤ K) (fin : P.Finite) (q : QuadraticDifferential P) :
    ∃ μ : Ball X, ‖μ.val‖ ≤ (K-1)/(K+1) ∧
      (∀ (p : Param X), ∀ᵐ z : ℂ, z ∈ p.U → ∀ e : Coordinate X, p.f z ∈ e.val.source →
        let v := q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2
        μ.val p z = (((K-1)/(K+1) : ℝ) : ℂ) * conj v / (‖v‖ : ℂ)) ∧
      ∀ g : X ≃ₜ Z, (∃ L, RingQC L g) →
        (∀ (p : Param X) (y : Z),
          let w := chartAt ℂ y ∘ g ∘ p.f
          ∀ᵐ z : ℂ, z ∈ p.U → g (p.f z) ∈ (chartAt ℂ y).source →
            DifferentiableAt ℝ w z ∧ ∃ (e : Coordinate X) (d : ℂ) (T : ℂ →L[ℝ] ℂ),
            p.f z ∈ e.val.source ∧
            q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2 = d^2 ∧
            fderiv ℝ w z = T.comp (scale d) ∧ ‖T‖ = ‖T 1‖ ∧ ‖T‖^2 = K * jac T) →
        Solves μ g := by
  have pos : 0 < K := by linarith
  have kp : 0 < K+1 := by positivity
  have kn : 0 ≤ (K-1)/(K+1) := div_nonneg (sub_nonneg.mpr one) kp.le
  have kl : (K-1)/(K+1) < 1 := (div_lt_iff₀ kp).mpr (by linarith)
  obtain ⟨μ,m,eq⟩ := quadratic_tensor fin (opposite q) kn kl
  have formula (p : Param X) : ∀ᵐ z : ℂ, z ∈ p.U → ∀ e : Coordinate X, p.f z ∈ e.val.source →
      let v := q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2
      μ.val p z = (((K-1)/(K+1) : ℝ) : ℂ) * conj v / (‖v‖ : ℂ) := by
    filter_upwards [eq p] with z h hz e he
    simpa [opposite] using h hz e he
  refine ⟨μ,m,formula,?_⟩
  intro g qc sharp
  refine ⟨qc,fun p y => ?_⟩
  filter_upwards [formula p, sharp p y] with z coeff s hz hy
  obtain ⟨diff,e,d,T,he,hd,der,n,j⟩ := s hz hy
  refine ⟨diff,?_⟩
  rw [der,coeff hz e he,hd]
  exact horizontal_tensor pos n j d

end Teichmuller.Hubbard
end
