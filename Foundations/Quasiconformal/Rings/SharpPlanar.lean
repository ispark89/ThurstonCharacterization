/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.PreferredBounds
public import Foundations.Quasiconformal.Weyl.PlanarWeyl
public import Foundations.Quasiconformal.Rings.ConjugateRing

@[expose] public section
open Surface Surface.FiniteType
/-! # Sharp local distortion by repeated squaring -/
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.Rings
open Surface.Beltrami Weyl

private theorem linear_parts (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L u = dz L * u + dbar L * conj u := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    L u = L (u.re • (1 : ℂ) + u.im • I) := congrArg L e
    _ = _ := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      apply Complex.ext <;> simp [dz,dbar] <;> ring

private def doubled (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  L.comp ((Quasiconformal.Tensor.scale (conj (dz L))).comp L)

private theorem doubled_norm (L : ℂ →L[ℝ] ℂ) :
    ‖dz (doubled L)‖ = ‖dz L‖ * (‖dz L‖^2 + ‖dbar L‖^2) ∧
    ‖dbar (doubled L)‖ = ‖dbar L‖ * (2 * ‖dz L‖^2) := by
  let A := dz L
  let B := dbar L
  have cross (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * conj a := by
    rw [← normSq_eq_norm_sq,mul_conj]
  have act (z : ℂ) : doubled L z = A * ((‖A‖^2 + ‖B‖^2 : ℝ) : ℂ) * z +
      B * ((2 * ‖A‖^2 : ℝ) : ℂ) * conj z := by
    change L (L z * conj (dz L)) = _
    rw [linear_parts L,linear_parts L z,map_mul,map_add,map_mul,map_mul,starRingEnd_self_apply,
      starRingEnd_self_apply,ofReal_add,ofReal_mul,ofReal_ofNat,cross,cross]
    unfold A B
    ring
  have h (a b : ℂ) :
      ((a + b - I * (a * I + b * -I)) / 2 = a) ∧
      ((a + b + I * (a * I + b * -I)) / 2 = b) := by
    constructor <;> apply Complex.ext <;> simp <;> ring
  unfold dz dbar at *
  simp only [act,map_one,mul_one,conj_I]
  rw [(h _ _).1,(h _ _).2,norm_mul,norm_mul,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact ⟨rfl,rfl⟩

/-- Differentials of univalent ring germs at arbitrary base points. -/
private def Realized (K : ℝ) (L : ℂ →L[ℝ] ℂ) : Prop :=
  ∃ (D : Set ℂ) (f : ℂ → ℂ) (x : ℂ), RingOn K D f ∧ IsOpen D ∧
    ContinuousOn f D ∧ InjOn f D ∧ x ∈ D ∧ HasFDerivAt f L x

private theorem Realized.double {K : ℝ} {L : ℂ →L[ℝ] ℂ} (r : Realized K L) (nz : dz L ≠ 0) :
    Realized (K*K) (doubled L) := by
  obtain ⟨D,f,x,q,op,c,i,hx,d⟩ := r
  let a := conj (dz L)
  let w (z : ℂ) := (z - f x) * a + x
  have h : w (f x) = x := by simp [w]
  have nw : a ≠ 0 := by simp [a,nz]
  have wi : Function.Injective w := by
    intro u v eq
    exact sub_left_inj.mp (mul_right_cancel₀ nw (add_right_cancel eq))
  have wd (z : ℂ) : HasDerivAt w a z := by
    simpa [w] using (((hasDerivAt_id' z).sub_const (f x)).mul_const a).add_const x
  have dr : HasFDerivAt w (Quasiconformal.Tensor.scale a) (f x) :=
    (wd _).hasFDerivAt.restrictScalars ℝ
  have p := q.post (show Differentiable ℂ w from fun z => (wd z).differentiableAt).differentiableOn
    wi.injOn
  let g := w ∘ f
  have cg : ContinuousOn g D := (show Continuous w from continuous_iff_continuousAt.mpr fun z =>
    (wd z).continuousAt).comp_continuousOn c
  let E := D ∩ g ⁻¹' D
  have maps : MapsTo g E D := fun _ ht => ht.2
  have sub : E ⊆ D := inter_subset_left
  have gx : g x = x := h
  have dd : HasFDerivAt f L (g x) := gx.symm ▸ d
  refine ⟨E,f ∘ g,x,⟨one_le_mul_of_one_le_of_one_le q.1 q.1,?_⟩,cg.isOpen_inter_preimage op op,c.comp (cg.mono sub) maps,
    i.comp ((wi.comp_injOn i).mono sub) maps,⟨hx,show g x ∈ D by rwa [gx]⟩,
    dd.comp x (dr.comp x d)⟩
  intro A ha
  obtain ⟨B,b,lo,hi⟩ := p.2 A (ha.trans sub)
  obtain ⟨C,t,l,u⟩ := q.2 B (b.symm ▸ (maps.mono_left ha).image_subset)
  have hk := zero_le_one.trans q.1
  refine ⟨C,by rw [t,b,image_image]; rfl,?_,?_⟩
  · rw [← div_div]
    exact (div_le_div_of_nonneg_right lo hk).trans l
  · rw [mul_assoc]
    exact u.trans (mul_le_mul_of_nonneg_left hi hk)

private def Excess (r : ℝ) : Prop :=
  ∃ (K : ℝ) (L : ℂ →L[ℝ] ℂ), Realized K L ∧ ‖dbar L‖ < ‖dz L‖ ∧
    r * K * (‖dz L‖ - ‖dbar L‖) ≤ ‖dz L‖ + ‖dbar L‖

private theorem Excess.square {r : ℝ} (e : Excess r) (hr : 0 ≤ r) : Excess (r*r) := by
  obtain ⟨K,L,g,h,p⟩ := e
  have a := lt_of_le_of_lt (norm_nonneg _) h
  have hk : 0 ≤ K := by
    obtain ⟨_,_,_,q,_⟩ := g
    exact zero_le_one.trans q.1
  refine ⟨K*K,doubled L,g.double (norm_pos_iff.mp a),?_⟩
  rw [(doubled_norm L).1,(doubled_norm L).2]
  constructor
  · linarith [mul_pos a (sq_pos_of_pos (sub_pos.mpr h))]
  · have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hr hk) (sub_nonneg.mpr h.le)) p 2) a.le
    linarith only [t]

private theorem no_excess {r : ℝ} (e : Excess r) (hr : 1 < r) : False := by
  obtain ⟨M,b⟩ := linear_energy
  have bound : ∀ t, Excess t → t ≤ 2*M := by
    rintro t ⟨K,L,⟨D,f,x,q,o,c,i,hx,d⟩,lt,le⟩
    have kp := zero_lt_one.trans_le q.1
    have j : 0 ≤ jac L := by
      rw [jac_eq]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) lt.le 2)
    have en := b q.1 q o c i x hx d.differentiableAt
    rw [d.fderiv] at en
    specialize en j
    rw [jac_eq] at en
    have hp := add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg _) lt) (norm_nonneg (dbar L))
    apply le_of_mul_le_mul_right _ (mul_pos (mul_pos kp (sub_pos.mpr lt)) hp)
    linarith only [mul_le_mul_of_nonneg_right le hp.le,en,sq_nonneg (‖dz L‖ - ‖dbar L‖)]
  have seq : ∀ n : ℕ, ∃ t, Excess t ∧ 1 + n * (r-1) ≤ t ∧ r ≤ t := by
    intro n
    induction n with
    | zero => exact ⟨r,e,by simp [hr.le],le_rfl⟩
    | succ n ih =>
      obtain ⟨t,h,l,k⟩ := ih
      refine ⟨t*t,h.square (by linarith),?_,?_⟩
      · push_cast
        nlinarith [sq_nonneg (t-1)]
      · nlinarith [sq_nonneg (t-1)]
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*M)/(r-1))
  obtain ⟨t,ht,lt,_⟩ := seq n
  linarith [(div_lt_iff₀ (sub_pos.mpr hr)).mp hn,bound t ht]

/-- Sharp pointwise estimate, with no global orientation requirement. -/
theorem RingOn.sharp_ratio {K : ℝ} {D : Set ℂ} {f : ℂ → ℂ} (q : RingOn K D f)
    (o : IsOpen D) (c : ContinuousOn f D) (i : InjOn f D) (x : ℂ) (hx : x ∈ D)
    (d : DifferentiableAt ℝ f x) (j : 0 ≤ jac (fderiv ℝ f x)) :
    ‖dbar (fderiv ℝ f x)‖ ≤ (K-1)/(K+1) * ‖dz (fderiv ℝ f x)‖ := by
  let L := fderiv ℝ f x
  have kp := zero_lt_one.trans_le q.1
  obtain ⟨k,_,lt,b⟩ := q.dilatation o c i
  have h : ‖dbar L‖ ≤ k * ‖dz L‖ := b x hx d j
  change ‖dbar L‖ ≤ _ * ‖dz L‖
  by_cases z : ‖dz L‖ = 0
  · simpa [z] using h
  have l : ‖dbar L‖ < ‖dz L‖ := h.trans_lt (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)) lt)
  by_contra! bad
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < K+1)] at bad
  have p := mul_pos kp (sub_pos.mpr l)
  apply no_excess (r := (‖dz L‖ + ‖dbar L‖) / (K * (‖dz L‖ - ‖dbar L‖)))
  · refine ⟨K,L,⟨D,f,x,q,o,c,i,hx,d.hasFDerivAt⟩,l,?_⟩
    rw [mul_assoc,div_mul_cancel₀ _ p.ne']
  · rw [lt_div_iff₀ p]
    linarith

end Quasiconformal.Rings
end
