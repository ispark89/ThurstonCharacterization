/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.AffineStretch
public import Foundations.Quasiconformal.Tensor.CylinderParam

@[expose] public section
open Teichmuller.Extremal Surface Surface.FiniteType
/-! # A constant Beltrami coefficient stretches a cylinder

The comparison on every univalent patch is holomorphic by the planar
Weyl theorem. The vertical stretch commutes with all real translations
and fixes the central axis, preserving both the period and marked core. -/
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami Weyl

variable {K : ℝ}

private def vertical (kp : 1 ≤ K) : ℂ ≃ₜ ℂ where
  toFun := stretch 1 K
  invFun := stretch 1 K⁻¹
  left_inv z := by
    have k := (zero_lt_one.trans_le kp).ne'
    apply Complex.ext <;> simp [stretch_apply,inv_mul_cancel_left₀ k]
  right_inv z := by
    have k := (zero_lt_one.trans_le kp).ne'
    apply Complex.ext <;> simp [stretch_apply,mul_inv_cancel_left₀ k]
  continuous_toFun := (stretch 1 K).continuous
  continuous_invFun := (stretch 1 K⁻¹).continuous

private theorem vertical_solution (kp : 1 ≤ K) (z : ℂ) :
    dbar (fderiv ℝ (vertical kp) z) =
      -(((K-1)/(K+1) : ℝ) : ℂ) * dz (fderiv ℝ (vertical kp) z) := by
  change dbar (fderiv ℝ (stretch 1 K) z) = _ * dz (fderiv ℝ (stretch 1 K) z)
  have e : (K:ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : K+1 ≠ 0)
  rw [(stretch 1 K).hasFDerivAt.fderiv]
  simp [dbar,dz,stretch_apply,← mul_assoc]
  field_simp
  ring_nf
  rw [I_sq]
  ring

private theorem vertical_in (kp : 1 ≤ K) {h : ℝ} {z : ℂ} (hz : z ∈ strip (K*h)) :
    (vertical kp).symm z ∈ strip h := by
  have k := zero_lt_one.trans_le kp
  change |(stretch 1 K⁻¹ z).im| < h/2
  simp only [stretch_apply,one_mul,add_im,ofReal_im,zero_add,mul_I_im,ofReal_re,
    abs_mul, abs_of_pos (inv_pos.mpr k),inv_mul_lt_iff₀ k]
  rw [← mul_div_assoc]
  exact hz

private theorem vertical_real (kp : 1 ≤ K) (x : ℝ) : (vertical kp).symm x = (x : ℂ) := by
  change stretch 1 K⁻¹ x = _
  simp [stretch_apply]

private theorem vertical_deck (kp : 1 ≤ K) (z w : ℂ) (x : ℝ) :
    (vertical kp).symm z = (vertical kp).symm w + (x : ℂ) ↔ z = w + x := by
  have e : (vertical kp).symm (w+x) = (vertical kp).symm w + (x : ℂ) := by
    change stretch 1 K⁻¹ (w+x) = stretch 1 K⁻¹ w + (x : ℂ)
    rw [map_add,show stretch 1 K⁻¹ x = (x : ℂ) from vertical_real kp x]
  rw [← e,(vertical kp).symm.injective.eq_iff]

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] {P : Set X}

private theorem univalent_window (A : Cylinder P) {x : ℂ} (hx : x ∈ strip A.h) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ strip A.h ∧ InjOn A.g U := by
  let U := strip A.h ∩ {z : ℂ | |z.re - x.re| < A.c/2}
  have cp := A.cpos
  have op : IsOpen (strip A.h) := isOpen_lt Complex.continuous_im.abs continuous_const
  refine ⟨U,op.inter (isOpen_lt (Complex.continuous_re.sub continuous_const).abs
    continuous_const),⟨hx,by simpa using half_pos cp⟩,inter_subset_left,?_⟩
  intro z hz w hw e
  obtain ⟨n,h⟩ := (A.embedded z hz.1 w hw.1).mp e
  have he := congrArg Complex.re h
  simp only [Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at he
  obtain ⟨a,b⟩ := abs_lt.mp (show |z.re - x.re| < A.c/2 from hz.2)
  obtain ⟨c,d⟩ := abs_lt.mp (show |w.re - x.re| < A.c/2 from hw.2)
  have lo : (-1:ℝ) < n := (mul_lt_mul_iff_of_pos_right cp).mp (by linarith)
  have hi : (n:ℝ) < 1 := (mul_lt_mul_iff_of_pos_right cp).mp (by linarith)
  norm_cast at lo hi
  have hn : n = 0 := by omega
  simpa [hn] using h

variable [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space Z] [SecondCountableTopology Z] [IsManifold 𝓘(ℂ) ω Z]
  {μ : Ball X} {g : X ≃ₜ Z}

omit [SecondCountableTopology X] [SecondCountableTopology Z] in
private theorem vertical_holomorphic (A : Cylinder P) (kp : 1 ≤ K) (sol : Solves μ g)
    (const : ∀ (U : Set ℂ) (op : IsOpen U) (sub : U ⊆ strip A.h) (inj : InjOn A.g U),
      ∀ᵐ z : ℂ, z ∈ U → μ.val (cylinderParam A U op sub inj) z = -(((K-1)/(K+1):ℝ):ℂ)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ A.g ∘ (vertical kp).symm) (strip (K*A.h)) := by
  intro x hx
  let w := vertical kp
  let z := w.symm x
  have hz : z ∈ strip A.h := vertical_in kp hx
  let y := g (A.g z)
  let d := chartAt ℂ y
  let f := g ∘ A.g
  let F := f ∘ w.symm
  have my : y ∈ d.source := mem_chart_source _ _
  obtain ⟨W,ow,wz,iw,jw⟩ := univalent_window A hz
  let U := W ∩ f ⁻¹' d.source
  have c : ContinuousOn f W := g.continuous.comp_continuousOn (A.hol.continuousOn.mono iw)
  have op : IsOpen U := c.isOpen_inter_preimage ow d.open_source
  have zu : z ∈ U := ⟨wz,my⟩
  have sub : U ⊆ strip A.h := inter_subset_left.trans iw
  have inj : InjOn A.g U := jw.mono inter_subset_left
  let p := cylinderParam A U op sub inj
  obtain ⟨_,q⟩ := sol.1
  obtain ⟨r,cf,jf⟩ := q.patch (A.hol.mono sub) inj y (fun _ h => h.2)
  have a : Admissible U (d ∘ f) := r.admissible op cf jf
  have b : Admissible U w := Admissible.smooth op (stretch 1 K).contDiff
  have eq : EqOn ((d ∘ F) ∘ w) (d ∘ f) U := by
    intro t _
    simp only [F,Function.comp_apply,Homeomorph.symm_apply_apply]
  have comp : ∀ t ∈ U, DifferentiableAt ℂ (d ∘ F) (w t) := by
    apply Weyl.factor op a b w.injective.injOn (fun o _ => w.isOpenMap _ o) eq (μ := μ.val p)
    filter_upwards [sol.2 p y,const U op sub inj,ae_bound (μ.val p)] with t e v m ht
    refine ⟨m.trans_lt (local_norm μ p),(e ht ht.2).2,?_⟩
    rw [show μ.val p t = -(((K-1)/(K+1):ℝ):ℂ) from v ht]
    exact vertical_solution kp t
  have dx := comp z zu
  rw [show w z = x from w.apply_symm_apply x] at dx
  have cont : ContinuousAt F x := (c.continuousAt (ow.mem_nhds wz)).comp (f := w.symm) (x := x)
    w.symm.continuous.continuousAt
  exact ((inCharts (f := F) (x := x) (p := x) (q := y) (mem_chart_source _ _) my).mpr
    ⟨cont,dx⟩).mdifferentiableWithinAt

omit [SecondCountableTopology X] [SecondCountableTopology Z] in
/-- A Beltrami coefficient equal to -(K-1)/(K+1) in the cylinder's flat
coordinate multiplies the modulus by K, carrying the core to its image. -/
theorem stretch_cylinder (A : Cylinder P) (kp : 1 ≤ K) (sol : Solves μ g)
    (const : ∀ (U : Set ℂ) (op : IsOpen U) (sub : U ⊆ strip A.h) (inj : InjOn A.g U),
      ∀ᵐ z : ℂ, z ∈ U → μ.val (cylinderParam A U op sub inj) z = -(((K-1)/(K+1):ℝ):ℂ)) :
    ∃ B : Cylinder (g '' P), B.modulus = K * A.modulus ∧ B.core = g '' A.core := by
  let w := vertical kp
  let B : Cylinder (g '' P) := {
    h := K*A.h
    c := A.c
    hpos := mul_pos (zero_lt_one.trans_le kp) A.hpos
    cpos := A.cpos
    g := g ∘ A.g ∘ w.symm
    hol := vertical_holomorphic A kp sol const
    avoids := fun z hz e => A.avoids (w.symm z) (vertical_in kp hz)
      (g.injective.mem_set_image.mp e)
    embedded := by
      intro z hz v hv
      simp only [Function.comp_apply,g.injective.eq_iff]
      rw [A.embedded (w.symm z) (vertical_in kp hz) (w.symm v) (vertical_in kp hv)]
      exact exists_congr fun n : ℤ => by
        simpa only [Complex.ofReal_mul,Complex.ofReal_intCast] using
          vertical_deck kp z v ((n:ℝ) * A.c) }
  refine ⟨B,mul_div_assoc _ _ _,?_⟩
  change range (fun x : ℝ => g (A.g (w.symm x))) = g '' range (fun x : ℝ => A.g x)
  rw [← range_comp]
  simp only [w,vertical_real,Function.comp_def]

omit [SecondCountableTopology X] [SecondCountableTopology Z] in
/-- A Beltrami coefficient equal to -(K-1)/(K+1) in the cylinder's flat
coordinate multiplies the modulus by K, carrying the core to its image. -/
theorem stretch_cylinder_region (A : Cylinder P) (kp : 1 ≤ K) (sol : Solves μ g)
    (const : ∀ (U : Set ℂ) (op : IsOpen U) (sub : U ⊆ strip A.h) (inj : InjOn A.g U),
      ∀ᵐ z : ℂ, z ∈ U → μ.val (cylinderParam A U op sub inj) z = -(((K-1)/(K+1):ℝ):ℂ)) :
    ∃ B : Cylinder (g '' P), B.modulus = K * A.modulus ∧ B.core = g '' A.core ∧ B.region = g '' A.region := by
  let w := vertical kp
  let B : Cylinder (g '' P) := {
    h := K*A.h
    c := A.c
    hpos := mul_pos (zero_lt_one.trans_le kp) A.hpos
    cpos := A.cpos
    g := g ∘ A.g ∘ w.symm
    hol := vertical_holomorphic A kp sol const
    avoids := fun z hz e => A.avoids (w.symm z) (vertical_in kp hz)
      (g.injective.mem_set_image.mp e)
    embedded := by
      intro z hz v hv
      simp only [Function.comp_apply,g.injective.eq_iff]
      rw [A.embedded (w.symm z) (vertical_in kp hz) (w.symm v) (vertical_in kp hv)]
      exact exists_congr fun n : ℤ => by
        simpa only [Complex.ofReal_mul,Complex.ofReal_intCast] using
          vertical_deck kp z v ((n:ℝ) * A.c) }
  refine ⟨B,mul_div_assoc _ _ _,?_,?_⟩
  · change range (fun x : ℝ => g (A.g (w.symm x))) = g '' range (fun x : ℝ => A.g x)
    rw [← range_comp]
    simp only [w,vertical_real,Function.comp_def]
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨w.symm z,vertical_in kp hz,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨w z,?_,?_⟩
      · change |(stretch 1 K z).im| < K*A.h/2
        simp only [stretch_apply,one_mul,add_im,ofReal_im,zero_add,mul_I_im,ofReal_re,
          abs_mul,abs_of_pos (zero_lt_one.trans_le kp)]
        rw [mul_div_assoc]
        exact mul_lt_mul_of_pos_left hz (zero_lt_one.trans_le kp)
      · change g (A.g (w.symm (w z))) = _
        rw [w.symm_apply_apply]

end Quasiconformal.Tensor
end
