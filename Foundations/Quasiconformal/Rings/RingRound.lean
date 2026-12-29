/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.RingPatch
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
open Surface Surface.FiniteType
/-! # Openness of maps satisfying the ring condition

The image of a round annulus is the image of a nonconstant holomorphic
map on a strip. Annuli form a neighborhood basis when the center is
allowed to vary. -/
open Set Complex Metric
open scoped Manifold
noncomputable section
namespace Quasiconformal.Rings

/-- The exact modulus of a round annulus with arbitrary positive radii. -/
theorem round_ring_between (x : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ A : Cylinder (∅ : Set ℂ),
      A.region = {z : ℂ | a < dist z x ∧ dist z x < b} ∧
      A.modulus = Real.log (b/a) / (2*Real.pi) := by
  let h : ℝ := Real.log (b/a)
  let c : ℝ := 2 * Real.pi
  let d : ℝ := Real.log b - h/2
  let u (z : ℂ) := x + Complex.exp (z * I + d)
  have hb : 0 < b := ha.trans hab
  have rat : 1 < b/a := (lt_div_iff₀ ha).mpr (by simpa using hab)
  have hp : 0 < h := Real.log_pos rat
  have cp : 0 < c := mul_pos (by norm_num) Real.pi_pos
  have hol : Differentiable ℂ u := by unfold u; fun_prop
  have embedded (z w : ℂ) : u z = u w ↔ ∃ n : ℤ, z = w + (n : ℂ) * c := by
    unfold u
    rw [add_right_inj,Complex.exp_eq_exp_iff_exists_int]
    apply exists_congr
    intro n
    simp only [c,ofReal_mul,ofReal_ofNat]
    constructor
    · intro he
      apply mul_right_cancel₀ Complex.I_ne_zero
      linear_combination he
    · rintro rfl
      ring
  let A : Cylinder (∅ : Set ℂ) := {
    h := h
    c := c
    hpos := hp
    cpos := cp
    g := u
    hol := hol.mdifferentiable.mdifferentiableOn
    avoids := fun _ _ => notMem_empty _
    embedded := fun z _ w _ => embedded z w }
  have eq (z : ℂ) : z ∈ strip h ↔ a < dist (u z) x ∧ dist (u z) x < b := by
    have small : Real.exp (d - h/2) = a := by
      rw [show d - h/2 = Real.log b - Real.log (b/a) by unfold d h; ring,
        Real.exp_sub, Real.exp_log hb, Real.exp_log (div_pos hb ha)]
      field_simp
    have large : Real.exp (d + h/2) = b := by
      rw [show d + h/2 = Real.log b by unfold d; ring,Real.exp_log hb]
    rw [← small,← large,dist_eq_norm]
    simp only [u,add_sub_cancel_left,norm_exp,add_re,mul_I_re,ofReal_re,Real.exp_lt_exp,
      strip,mem_ofPred_eq,abs_lt]
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  refine ⟨A,Set.Subset.antisymm ?_ ?_,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (eq z).mp hz
  · intro z hz
    have ne : z - x ≠ 0 :=
      sub_ne_zero.mpr (dist_pos.mp (ha.trans hz.1))
    let w := (Complex.log (z - x) - d) / I
    have val : u w = z := by
      unfold u w
      rw [div_mul_cancel₀ _ I_ne_zero,sub_add_cancel,exp_log ne,add_sub_cancel]
    refine ⟨w,(eq w).mpr ?_,val⟩
    rw [val]
    exact hz

/-- The fixed-ratio annulus is the special case used in local energy. -/
theorem round_ring (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ A : Cylinder (∅ : Set ℂ),
      A.region = {z : ℂ | 2*r < dist z x ∧ dist z x < 4*r} ∧
      A.modulus = Real.log 2 / (2*Real.pi) := by
  obtain ⟨A,reg,modu⟩ := round_ring_between x (a := 2*r) (b := 4*r) (by positivity) (by linarith)
  refine ⟨A,reg,?_⟩
  rwa [show (4*r)/(2*r) = 2 by field_simp; ring] at modu

/-- The image of any subdomain of the parameter strip is open. -/
theorem _root_.Surface.FiniteType.Cylinder.open_image (B : Cylinder (∅ : Set ℂ)) {s : Set ℂ}
    (os : IsOpen s) (hs : s ⊆ strip B.h) : IsOpen (B.g '' s) := by
  have op : IsOpen (strip B.h) := isOpen_lt Complex.continuous_im.abs continuous_const
  have cv : Convex ℝ (strip B.h) := by
    have e : strip B.h = {z : ℂ | -(B.h / 2) < z.im} ∩ {z : ℂ | z.im < B.h / 2} := by
      ext z
      exact abs_lt (a := z.im) (b := B.h / 2)
    rw [e]
    exact (convex_halfSpace_gt Complex.imLm.isLinear _).inter
      (convex_halfSpace_lt Complex.imLm.isLinear _)
  have an := (mdifferentiableOn_iff_differentiableOn.mp B.hol).analyticOnNhd op
  rcases an.is_constant_or_isOpen cv.isPreconnected with ⟨w,h⟩|ho
  · have hp := B.hpos
    have a : (0 : ℂ) ∈ strip B.h := by simpa [strip] using half_pos hp
    have b : (B.h:ℂ)/4*I ∈ strip B.h := by
      simp only [strip,mem_ofPred_eq,mul_I_im,div_ofNat_re,ofReal_re,
        abs_of_pos (show 0 < B.h/4 by positivity)]
      linarith
    obtain ⟨n,hn⟩ := (B.embedded _ a _ b).mp ((h _ a).trans (h _ b).symm)
    have hi := congrArg Complex.im hn
    simp at hi
    linarith
  · exact ho s hs os

theorem _root_.Surface.FiniteType.Cylinder.isOpen_region (B : Cylinder (∅ : Set ℂ)) : IsOpen B.region :=
  B.open_image (isOpen_lt Complex.continuous_im.abs continuous_const) (Subset.refl _)

/-- Ring control forces openness by testing a small off-centre annulus. -/
theorem RingOn.open_image {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ} (q : RingOn K D f)
    (op : IsOpen D) {U : Set ℂ} (ou : IsOpen U) (inc : U ⊆ D) : IsOpen (f '' U) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp (ou.inter op) x ⟨hx,inc hx⟩
  let r := ε / 8
  have hr : 0 < r := by unfold r; positivity
  let a : ℂ := x + ((3*r : ℝ) : ℂ)
  have ha : dist a x = 3*r := by
    rw [dist_eq_norm]
    simp [a,hr.le]
  obtain ⟨A,e,_⟩ := round_ring a hr
  have ax : x ∈ A.region := by
    rw [e,mem_ofPred_eq,dist_comm,ha]
    constructor <;> linarith
  have sub : A.region ⊆ U ∩ D := by
    intro z hz
    apply hb
    rw [e] at hz
    have d : dist z a < 4*r := hz.2
    rw [Metric.mem_ball]
    have h := dist_triangle z a x
    linarith [show r = ε/8 from rfl]
  obtain ⟨B,im,_,_⟩ := q.2 A (sub.trans inter_subset_right)
  refine ⟨B.region,?_,B.isOpen_region,?_⟩
  · rw [im]
    exact image_mono (sub.trans inter_subset_left)
  · rw [im]
    exact mem_image_of_mem f ax

end Quasiconformal.Rings
end
