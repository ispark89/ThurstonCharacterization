/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Cylinder
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
/-! # Disk deck transformations and the trace obstruction for short loops -/

open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Collar.Holonomy
open Complex

def disk := Metric.ball (0 : ℂ) 1

theorem origin : (0 : ℂ) ∈ disk := Metric.mem_ball_self one_pos

theorem inside {z : ℂ} : z ∈ disk ↔ normSq z < 1 := by
  rw [disk,Metric.mem_ball,dist_zero_right,← Complex.sq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

structure U where
  a : ℂ
  b : ℂ

namespace U

def valid (m : U) := normSq m.a - normSq m.b = 1
def tr (m : U) := m.a.re
def den (m : U) (z : ℂ) := conj m.b * z + conj m.a
def act (m : U) (z : ℂ) := (m.a * z + m.b) / m.den z

instance : Mul U := ⟨fun m n => ⟨m.a * n.a + m.b * conj n.b, m.a * n.b + m.b * conj n.a⟩⟩
instance : Inv U := ⟨fun m => ⟨conj m.a,-m.b⟩⟩
instance : Neg U := ⟨fun m => ⟨-m.a,-m.b⟩⟩

theorem mul_valid {m n : U} (hm : m.valid) (hn : n.valid) : (m*n).valid := by
  change normSq (m.a * n.a + m.b * conj n.b) - normSq (m.a * n.b + m.b * conj n.a) = 1
  rw [← (show (normSq m.a - normSq m.b)*(normSq n.a - normSq n.b) = 1 by rw [hm, hn, one_mul])]
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

theorem norm_eq {m : U} (hm : m.valid) (z : ℂ) :
    normSq (m.den z) - normSq (m.a*z + m.b) = 1 - normSq z := by
  rw [← (show (normSq m.a - normSq m.b)*(1 - normSq z) = 1 - normSq z by rw [hm, one_mul])]
  simp only [den,normSq_apply,add_re,add_im,mul_re,mul_im,conj_re,conj_im]
  ring

theorem den_ne {m : U} (hm : m.valid) {z : ℂ} (hz : z ∈ disk) : m.den z ≠ 0 := by
  intro e
  have h := norm_eq hm z
  rw [e,map_zero] at h
  linarith [inside.mp hz,normSq_nonneg (m.a*z+m.b)]

theorem maps {m : U} (hm : m.valid) : MapsTo m.act disk disk := by
  intro z hz
  rw [inside,act,normSq_div,div_lt_one (normSq_pos.mpr (den_ne hm hz))]
  linarith [norm_eq hm z, inside.mp hz]

theorem act_mul {m n : U} (hm : m.valid) (hn : n.valid) {z : ℂ} (hz : z ∈ disk) :
    (m*n).act z = m.act (n.act z) := by
  rw [act,act,div_eq_div_iff (den_ne (mul_valid hm hn) hz) (den_ne hm (maps hn hz))]
  have d := den_ne hn hz
  unfold den at *
  change ((m.a*n.a+m.b*conj n.b)*z+(m.a*n.b+m.b*conj n.a)) * _ =
    _ * (conj (m.a*n.b+m.b*conj n.a)*z + conj (m.a*n.a+m.b*conj n.b))
  simp only [act,den,map_add,map_mul,starRingEnd_self_apply]
  field_simp
  ring

theorem inv_valid {m : U} (hm : m.valid) : m⁻¹.valid := by
  change normSq (conj m.a) - normSq (-m.b) = 1
  simpa only [normSq_conj,normSq_neg] using (show normSq m.a - normSq m.b = 1 from hm)

theorem mul_inv {m : U} (hm : m.valid) : m*m⁻¹ = ⟨1,0⟩ := by
  change U.mk (m.a * conj m.a + m.b * conj (-m.b)) (m.a * -m.b + m.b * conj (conj m.a)) = _
  rw [map_neg,mul_neg,mul_conj,mul_conj,← sub_eq_add_neg,← ofReal_sub,show normSq m.a - normSq m.b = 1 from hm,
    ofReal_one,starRingEnd_self_apply]
  congr 1
  ring

theorem tr_symm (m n : U) : (m*n).tr = (n*m).tr := by
  change (m.a*n.a+m.b*conj n.b).re = (n.a*m.a+n.b*conj m.b).re
  simp only [add_re,mul_re,conj_re,conj_im]
  ring

theorem tr_inv (m : U) : m⁻¹.tr = m.tr := conj_re _

theorem tr_other (m n : U) : (m*n⁻¹).tr = 2 * m.tr * n.tr - (m*n).tr := by
  change (m.a*conj n.a+m.b*conj (-n.b)).re = 2*m.a.re*n.a.re - (m.a*n.a+m.b*conj n.b).re
  simp only [add_re,mul_re,conj_re,conj_im,neg_re,neg_im]
  ring

theorem tr_neg (m : U) : (-m).tr = -m.tr := neg_re _
theorem tr_neg_left (m n : U) : (-m*n).tr = -(m*n).tr := by
  change (-m.a*n.a+ -m.b*conj n.b).re = -(m.a*n.a+m.b*conj n.b).re
  rw [neg_mul,neg_mul,← neg_add,neg_re]

theorem tr_rotate {m n : U} (hn : n.valid) : (n*(m*n)⁻¹).tr = m.tr := by
  change (n.a*conj (m.a*n.a+m.b*conj n.b)+n.b*conj (-(m.a*n.b+m.b*conj n.a))).re = m.a.re
  rw [← one_mul m.a.re,← (show normSq n.a - normSq n.b = 1 from hn)]
  simp only [add_re,mul_re,conj_re,conj_im,neg_re,neg_im,add_im,mul_im,normSq_apply]
  ring

def gap (x y z : ℝ) := x^2 + y^2 + z^2 - 2*x*y*z - 1

theorem comm_trace {m n : U} (hm : m.valid) (hn : n.valid) :
    (m*n*(n*m)⁻¹).tr = 1 + 2*gap m.tr n.tr (m*n).tr := by
  rw [tr_other,tr_symm n m]
  have eq : (m*n*(n*m)).tr = 4*m.tr*n.tr*(m*n).tr - 2*m.tr^2 - 2*n.tr^2 + 1 := by
    change ((m.a*n.a+m.b*conj n.b)*(n.a*m.a+n.b*conj m.b) +
      (m.a*n.b+m.b*conj n.a)*conj (n.a*m.b+n.b*conj m.a)).re =
      4*m.a.re*n.a.re*(m.a*n.a+m.b*conj n.b).re-2*m.a.re^2-2*n.a.re^2+1
    simp only [add_re,mul_re,conj_re,conj_im,add_im,mul_im]
    simp only [valid,normSq_apply] at hm hn
    linear_combination (n.a.im^2-n.a.re^2-n.b.re^2-n.b.im^2)*hm + (1-2*m.a.re^2)*hn
  rw [eq]
  unfold gap
  ring
end U


variable {X : Type} {p : ℂ → X}

def Deck (p : ℂ → X) (m : U) : Prop := m.valid ∧ ∀ z ∈ disk, p (m.act z) = p z

namespace Deck
open U

theorem mul {m n : U} (hm : Deck p m) (hn : Deck p n) : Deck p (m*n) := by
  refine ⟨mul_valid hm.1 hn.1, fun z hz => ?_⟩
  rw [act_mul hm.1 hn.1 hz,hm.2 _ (maps hn.1 hz),hn.2 z hz]

theorem inv {m : U} (hm : Deck p m) : Deck p m⁻¹ := by
  have i := inv_valid hm.1
  refine ⟨i, fun z hz => ?_⟩
  rw [← hm.2 _ (maps i hz),← act_mul hm.1 i hz,mul_inv hm.1]
  simp [act,den]

theorem neg {m : U} (hm : Deck p m) : Deck p (-m) := by
  refine ⟨?_,fun z hz => ?_⟩
  · change normSq (-m.a) - normSq (-m.b) = 1
    rw [normSq_neg,normSq_neg,hm.1]
  rw [← hm.2 z hz]
  change p ((-m.a*z+ -m.b)/(conj (-m.b)*z+conj (-m.a))) = _
  rw [map_neg,map_neg,neg_mul,neg_mul,← neg_add,← neg_add,neg_div_neg_eq]
  rfl

theorem hol {m : U} (hm : m.valid) : DifferentiableOn ℂ m.act disk := by
  unfold act
  apply DifferentiableOn.div
  · fun_prop
  · unfold den; fun_prop
  · exact fun _ hz => den_ne hm hz

theorem fixed {m : U} (hm : m.valid) (lt : |m.tr| < 1) : ∃ z ∈ disk, m.act z = z := by
  have hab : m.a.re ^ 2 + m.a.im ^ 2 - normSq m.b = 1 := by
    simpa only [valid,normSq_apply,pow_two] using hm
  have hlt : m.a.re ^ 2 < 1 := by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) lt two_ne_zero
  let r := Real.sqrt (1 - m.a.re ^ 2)
  have rpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have rsq : r^2 = 1 - m.a.re ^ 2 := Real.sq_sqrt (by linarith)
  obtain ⟨s,hs,hi⟩ : ∃ s : ℝ, s^2 = 1 - m.a.re ^ 2 ∧ 0 ≤ m.a.im*s := by
    rcases le_total 0 m.a.im with h|h
    · exact ⟨r,rsq,mul_nonneg h rpos.le⟩
    · exact ⟨-r,by rw [neg_sq,rsq],mul_nonneg_of_nonpos_of_nonpos h (by linarith)⟩
  let d := ((m.a.im+s:ℝ):ℂ)
  have greater : normSq m.b < normSq d := by
    rw [show d = _ from rfl,normSq_ofReal]
    nlinarith
  have nz := normSq_pos.mp ((normSq_nonneg _).trans_lt greater)
  let z := I*m.b/d
  have hz : z ∈ disk := by
    rw [inside,show z = _ from rfl,normSq_div,map_mul,normSq_I,one_mul]
    exact (div_lt_one (normSq_pos.mpr nz)).mpr greater
  refine ⟨z,hz,?_⟩
  rw [act,div_eq_iff (den_ne hm hz)]
  have e : m.a - conj m.a = 2*I*m.a.im := by
    apply Complex.ext <;> simp; ring
  have sq : d^2 - 2*m.a.im*d + (normSq m.b:ℂ) = 0 := by
    unfold d
    norm_cast
    nlinarith
  unfold den z
  field_simp
  rw [show conj m.a = m.a - 2*I*m.a.im by linear_combination -e,
    show I*m.b * conj m.b = I*(normSq m.b:ℂ) by rw [← mul_conj]; ring]
  linear_combination m.b*sq + (2*m.a.im*d*m.b-m.b*↑(normSq m.b))*(I_sq)

variable [TopologicalSpace X]

theorem trace {m : U} (hm : Deck p m) (cov : IsCoveringMap (disk.domRestrict p)) :
    1 ≤ |m.tr| := by
  by_contra! lt
  obtain ⟨z,hz,he⟩ := fixed hm.1 lt
  let f : disk → disk := fun w => ⟨m.act w, maps hm.1 w.property⟩
  have cf : Continuous f := (hol hm.1).continuousOn.domRestrict.subtype_mk _
  let : ContractibleSpace disk := (convex_ball (0:ℂ) (1:ℝ)).contractibleSpace ⟨_,origin⟩
  have eq : f = id := cov.eq_of_comp_eq cf continuous_id
    (funext fun w => hm.2 _ w.property) ⟨z,hz⟩ (Subtype.ext he)
  have all (w) (hw : w ∈ disk) : m.a * w + m.b = w*m.den w :=
    (div_eq_iff (den_ne hm.1 hw)).mp (congrArg Subtype.val (congrFun eq ⟨w,hw⟩))
  have hb : m.b = 0 := by simpa using all 0 origin
  have h := all (1/2) (by rw [inside,normSq_div]; norm_num)
  have ea : m.a = conj m.a := by
    simp only [hb,den,map_zero,zero_mul,zero_add,add_zero] at h
    linear_combination (2:ℂ)*h
  have im : m.a.im = 0 := by
    have h' := congrArg Complex.im ea
    rw [conj_im] at h'; linarith
  have det := hm.1
  rw [valid,hb,map_zero,normSq_apply,im] at det
  unfold tr at lt
  nlinarith [sq_abs m.a.re,abs_nonneg m.a.re]

end Deck


namespace TraceDescent

open U

/-- A trace triple in a fixed deck group. Rotating the generators or
inverting the second generator keeps the triple in the same group. -/
def Triple (p : ℂ → X) (x y z : ℝ) : Prop :=
  ∃ m n : U, Deck p m ∧ Deck p n ∧ m.tr = x ∧ n.tr = y ∧ (m*n).tr = z

variable {x y z : ℝ}

theorem Triple.swap (t : Triple p x y z) : Triple p y x z := by
  obtain ⟨m,n,hm,hn,rfl,rfl,rfl⟩ := t
  exact ⟨n,m,hn,hm,rfl,rfl,tr_symm _ _⟩

theorem Triple.rotate (t : Triple p x y z) : Triple p y z x := by
  obtain ⟨m,n,hm,hn,rfl,rfl,rfl⟩ := t
  exact ⟨n,(m*n)⁻¹,hn,(hm.mul hn).inv,rfl,tr_inv _,tr_rotate hn.1⟩

theorem Triple.flip (t : Triple p x y z) : Triple p x y (2*x*y-z) := by
  obtain ⟨m,n,hm,hn,rfl,rfl,rfl⟩ := t
  exact ⟨m,n⁻¹,hm,hn.inv,rfl,tr_inv _,tr_other m n⟩

theorem Triple.neg (t : Triple p x y z) : Triple p (-x) y (-z) := by
  obtain ⟨m,n,hm,hn,rfl,rfl,rfl⟩ := t
  exact ⟨-m,n,hm.neg,hn,tr_neg _,rfl,tr_neg_left _ _⟩

theorem swap_gap (x y z : ℝ) : gap y x z = gap x y z := by unfold gap; ring
theorem rotate_gap (x y z : ℝ) : gap y z x = gap x y z := by unfold gap; ring
theorem flip_gap (x y z : ℝ) : gap x y (2*x*y-z) = gap x y z := by unfold gap; ring
theorem neg_gap (x y z : ℝ) : gap (-x) y (-z) = gap x y z := by unfold gap; ring

/-- If the third coordinate is largest and the gap is positive, it lies
on the upper branch of the quadratic. -/
theorem rise (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (pos : 0 < gap x y z) : Real.sqrt (gap x y z) ≤ z - x*y := by
  have hy := hx.trans hxy
  have h1 : gap x y y ≤ 0 := by
    rw [show gap x y y = (x-1)*(x+1-2*y^2) by unfold gap; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  have h2 : 0 ≤ z - x*y := by
    by_contra! h
    have eq : gap x y z = gap x y y + (z-y)*(y+z-2*x*y) := by
      unfold gap
      ring
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyz)
      (show y+z-2*x*y ≤ 0 by linarith)]
  refine (Real.sqrt_le_iff.mpr ⟨h2,?_⟩)
  have h3 := mul_nonneg (show 0 ≤ x^2-1 by nlinarith) (show 0 ≤ y^2-1 by nlinarith)
  unfold gap
  linarith

variable [TopologicalSpace X] (cov : IsCoveringMap (disk.domRestrict p))

include cov in
theorem third (t : Triple p x y z) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (small : gap x y z < 4) : 1 ≤ z := by
  obtain ⟨m,n,hm,hn,rfl,rfl,rfl⟩ := t
  by_contra! lt
  have neg : (m*n).tr ≤ -1 := by
    have h := (hm.mul hn).trace cov
    rw [le_abs] at h
    rcases h with h|h <;> linarith
  have hv := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hx hy)
    (show 1 ≤ -(m*n).tr by linarith)
  unfold gap at small
  nlinarith

include cov in
theorem sorted_step (t : Triple p x y z) (hx : 1 ≤ x) (xy : x ≤ y) (yz : y ≤ z)
    (pos : 0 < gap x y z) (small : gap x y z < 4) :
    ∃ a b c : ℝ, Triple p a b c ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      gap a b c = gap x y z ∧ a+b+c + Real.sqrt (gap x y z) ≤ x+y+z := by
  have h := rise hx xy yz pos
  have ht := third cov t.flip hx (hx.trans xy) (by rwa [flip_gap])
  exact ⟨_,_,_,t.flip,hx,hx.trans xy,ht,flip_gap _ _ _,
    by linarith [Real.sqrt_nonneg (gap x y z)]⟩

/- Sort the three traces by rotations and swaps. -/
include cov in
theorem step (t : Triple p x y z) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (pos : 0 < gap x y z) (small : gap x y z < 4) :
    ∃ a b c : ℝ, Triple p a b c ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      gap a b c = gap x y z ∧ a+b+c + Real.sqrt (gap x y z) ≤ x+y+z := by
  have rearrange {u v w : ℝ} (s : Triple p u v w) (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v ≤ w)
      (g : gap u v w = gap x y z) (e : u+v+w = x+y+z) := by
    have h := sorted_step cov s hu huv hvw (by rwa [g]) (by rwa [g])
    rw [g,e] at h
    exact h
  rcases le_total x y with h|h
  · rcases le_total y z with j|j
    · exact rearrange t hx h j rfl rfl
    rcases le_total x z with k|k
    · exact rearrange t.rotate.rotate.swap hx k j (by unfold gap; ring) (by ring)
    exact rearrange t.rotate.rotate hz k h (by unfold gap; ring) (by ring)
  rcases le_total x z with j|j
  · exact rearrange t.swap hy h j (swap_gap _ _ _) (by ring)
  rcases le_total y z with k|k
  · exact rearrange t.rotate hy k j (rotate_gap _ _ _) (by ring)
  exact rearrange t.rotate.swap hz k h (by unfold gap; ring) (by ring)

/- Arbitrarily many strict decreases by a fixed positive amount are
impossible for triples of positive traces. -/
include cov in
theorem bound (k : ℕ) (t : Triple p x y z) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (pos : 0 < gap x y z) (small : gap x y z < 4) :
    k * Real.sqrt (gap x y z) ≤ x+y+z := by
  induction k generalizing x y z with
  | zero => simp; linarith
  | succ k ih =>
    obtain ⟨a,b,c,s,ha,hb,hc,g,e⟩ := step cov t hx hy hz pos small
    have h := ih s ha hb hc (by rwa [g]) (by rwa [g])
    rw [g] at h
    rw [Nat.cast_succ]
    linarith

include cov in
theorem signed (t : Triple p x y z) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (pos : 0 < gap x y z) : 4 ≤ gap x y z := by
  by_contra! small
  have hz := third cov t hx hy small
  obtain ⟨k,hk⟩ := exists_nat_gt ((x+y+z) / Real.sqrt (gap x y z))
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr pos)).mp hk).not_ge (bound cov k t hx hy hz pos small)

include cov in
theorem first (t : Triple p x y z) (hx : 1 ≤ x) (pos : 0 < gap x y z) :
    4 ≤ gap x y z := by
  have h : 1 ≤ |y| := by
    obtain ⟨m,n,hm,hn,rfl,rfl,rfl⟩ := t
    exact hn.trace cov
  rcases le_abs.mp h with h | h
  · exact signed cov t hx h pos
  have g : gap x (-y) (-z) = gap x y z := by unfold gap; ring
  rw [← g]
  exact signed cov t.swap.neg.swap hx h (by rwa [g])

end TraceDescent

/-- The trace gap of two deck transformations cannot lie in (0,4). -/
theorem no_small_gap [TopologicalSpace X] (cov : IsCoveringMap (disk.domRestrict p))
    {m n : U} (hm : Deck p m) (hn : Deck p n)
    (pos : 0 < U.gap m.tr n.tr (m*n).tr) : 4 ≤ U.gap m.tr n.tr (m*n).tr := by
  have t : TraceDescent.Triple p m.tr n.tr (m*n).tr := ⟨m,n,hm,hn,rfl,rfl,rfl⟩
  rcases le_abs.mp (hm.trace cov) with h | h
  · exact TraceDescent.first cov t h pos
  rw [← TraceDescent.neg_gap]
  exact TraceDescent.first cov t.neg h (by rwa [TraceDescent.neg_gap])


open U
/-- A translation of length a on a diameter, preceded by a rotation.
The input ray has direction w, the output ray has direction k²w. -/
def turn (a : ℝ) (k w : ℂ) : U :=
  ⟨k*Real.cosh a, k*w*Real.sinh a⟩

theorem turn_valid (a : ℝ) {k w : ℂ} (hk : normSq k = 1) (hw : normSq w = 1) :
    (turn a k w).valid := by
  simp only [valid, turn, map_mul, hk, hw, one_mul,normSq_ofReal,← pow_two,one_pow]
  exact Real.cosh_sq_sub_sinh_sq _

theorem radial {w : ℂ} (hw : normSq w = 1) (t : ℝ) :
    w * Real.tanh t ∈ disk := by
  rw [inside,map_mul,hw,one_mul,normSq_ofReal,← pow_two,Real.tanh_eq_sinh_div_cosh,div_pow,
    div_lt_one (sq_pos_of_pos (Real.cosh_pos _))]
  linarith [Real.cosh_sq_sub_sinh_sq t]

theorem turn_line (a t : ℝ) {k w : ℂ} (hk : normSq k = 1) (hw : normSq w = 1) :
    (turn a k w).act (w*Real.tanh t) = k^2*w*Real.tanh (a+t) := by
  rw [act,div_eq_iff (den_ne (turn_valid a hk hw) (radial hw t))]
  have kn : k*conj k = 1 := by rw [mul_conj,hk,ofReal_one]
  have wn : w*conj w = 1 := by rw [mul_conj,hw,ofReal_one]
  have eq : (turn a k w).den (w * Real.tanh t) = conj k *
      (↑(Real.sinh a)*↑(Real.tanh t)+↑(Real.cosh a)) := by
    simp only [turn,den,map_mul,conj_ofReal]
    linear_combination (conj k * ↑(Real.sinh a) * ↑(Real.tanh t))*wn
  rw [eq,show k^2*w*↑(Real.tanh (a+t)) * (conj k * (↑(Real.sinh a)*↑(Real.tanh t)+↑(Real.cosh a))) =
     k*w*↑(Real.tanh (a+t)) * (↑(Real.sinh a)*↑(Real.tanh t)+↑(Real.cosh a)) by
       linear_combination (k*w*↑(Real.tanh (a+t))*(↑(Real.sinh a)*↑(Real.tanh t)+↑(Real.cosh a)))*kn]
  have val : Real.cosh a * Real.tanh t + Real.sinh a =
      Real.tanh (a+t) * (Real.sinh a * Real.tanh t + Real.cosh a) := by
    rw [Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh]
    have ct := Real.cosh_pos t
    have cat := Real.cosh_pos (a+t)
    field_simp
    rw [Real.sinh_add,Real.cosh_add]
    ring
  have val' := congrArg Complex.ofReal val
  simp only [ofReal_add,ofReal_mul] at val'
  simp only [turn]
  linear_combination (k*w)*val'

theorem turn_deck [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk)
    (a : ℝ) {k w : ℂ} (hk : normSq k = 1) (hw : normSq w = 1)
    (line : ∀ t : ℝ, p (k^2*w*Real.tanh (a+t)) = p (w*Real.tanh t)) :
    Deck p (turn a k w) := by
  have v := turn_valid a hk hw
  let q := p ∘ (turn a k w).act
  have hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q disk :=
    hp.comp (Deck.hol v).mdifferentiableOn (maps v)
  let S := {z | ∀ᶠ x in 𝓝 z, q x = p x}
  have op : IsOpen disk := Metric.isOpen_ball
  have ini : (0 : ℂ) ∈ S := by
    apply extend_agreement op hq hp origin
    have cv : Continuous (fun t : ℝ => w*(Real.tanh t:ℂ)) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      fun_prop (disch := exact fun _ => (Real.cosh_pos _).ne')
    have lim : Tendsto (fun t : ℝ => w*(Real.tanh t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa using (cv.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
      filter_upwards [self_mem_nhdsWithin] with x hx
      have nz : w ≠ 0 := normSq_pos.mp (by rw [hw]; norm_num)
      exact mul_ne_zero nz (ofReal_ne_zero.mpr (by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_ne_zero (mt Real.sinh_eq_zero.mp hx) (Real.cosh_pos _).ne'))
    refine lim.frequently (Eventually.of_forall fun t => ?_).frequently
    change p ((turn a k w).act _) = _
    rw [turn_line a t hk hw,line]
  have all : disk ⊆ S := by
    apply (convex_ball (0:ℂ) (1:ℝ)).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨0,origin,ini⟩
    rintro z ⟨hz,hs⟩
    by_cases h : z ∈ S
    · exact h
    apply extend_agreement op hq hp hs
    apply (mem_closure_ne_iff_frequently_within (s := {w | q w = p w})).mp
    apply closure_mono (s := S) _ hz
    intro w hw'
    exact ⟨(show ∀ᶠ v in 𝓝 w, q v = p v from hw').self_of_nhds, fun e => h ((show w = z from e) ▸ hw')⟩
  exact ⟨v,fun z hz => (show ∀ᶠ x in 𝓝 z, q x = p x from all hz).self_of_nhds⟩

theorem fixed_gap (a b : ℝ) (w : ℂ) (hw : normSq w = 1) :
    gap (turn a 1 1).tr (turn b 1 w).tr (turn a 1 1 * turn b 1 w).tr =
    -(Real.sinh a * Real.sinh b * w.im)^2 := by
  have e : (turn a 1 1 * turn b 1 w).tr =
      Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b * w.re := by
    change ((turn a 1 1).a * (turn b 1 w).a + (turn a 1 1).b * conj (turn b 1 w).b).re = _
    simp only [turn,one_mul,add_re,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im]
    ring
  rw [e]
  simp only [tr,turn,one_mul,ofReal_re,gap]
  rw [normSq_apply] at hw
  linear_combination (1-Real.cosh b^2)*(Real.cosh_sq_sub_sinh_sq a) -
    Real.sinh a^2*(Real.cosh_sq_sub_sinh_sq b) + (Real.sinh a * Real.sinh b)^2*hw

theorem exchanged_gap (a b : ℝ) (k : ℂ) (hk : normSq k = 1) :
    gap (turn a (conj k) (k^2)).tr (turn b k 1).tr (turn a (conj k) (k^2) * turn b k 1).tr =
    (Real.sinh (a+b) * k.im)^2 := by
  have kn : k*conj k = 1 := by rw [mul_conj,hk,ofReal_one]
  have e : (turn a (conj k) (k^2) * turn b k 1).tr = Real.cosh (a+b) := by
    change ((turn a (conj k) (k^2)).a * (turn b k 1).a +
      (turn a (conj k) (k^2)).b * conj (turn b k 1).b).re = _
    suffices conj k*↑(Real.cosh a)*(k*↑(Real.cosh b)) +
        conj k*k^2*↑(Real.sinh a)*conj (k*1*↑(Real.sinh b)) = (Real.cosh (a+b):ℂ) from
      (congrArg Complex.re this).trans (ofReal_re _)
    simp only [map_mul,conj_ofReal,Real.cosh_add,ofReal_add,ofReal_mul,map_one]
    linear_combination (↑(Real.cosh a)*↑(Real.cosh b)+(k*conj k+1)*↑(Real.sinh a)*↑(Real.sinh b))*kn
  rw [e]
  simp only [tr,turn,mul_re,conj_re,ofReal_re,ofReal_im,mul_zero,sub_zero,gap]
  have c : Real.cosh a ^ 2 + Real.cosh b ^ 2 - 2*Real.cosh a*Real.cosh b*Real.cosh (a+b) =
      -Real.sinh (a+b)^2 := by
    rw [← show Real.cosh (a+b)^2-1 = Real.sinh (a+b)^2 by linarith [Real.cosh_sq_sub_sinh_sq (a+b)],
      Real.cosh_add]
    linear_combination (1-Real.cosh b^2)*(Real.cosh_sq_sub_sinh_sq a) -
      Real.sinh a^2*(Real.cosh_sq_sub_sinh_sq b)
  rw [normSq_apply] at hk
  linear_combination k.re^2*c + Real.cosh_sq_sub_sinh_sq (a+b) - Real.sinh (a+b)^2*hk


theorem exchanged_estimate (a b : ℝ) (k : ℂ) (ha : 0 < a) (hb : 0 < b)
    (hk : normSq k = 1) (u : 1 ≤ |k.re * Real.cosh a|) (v : 1 ≤ |k.re * Real.cosh b|)
    (bound : 4 ≤ (Real.sinh (a+b) * k.im)^2) : 1 ≤ Real.sinh a * Real.sinh b := by
  have proj (t : ℝ) (ht : 0 < t) (ht' : 1 ≤ |k.re * Real.cosh t|) :
      Real.cosh t * |k.im| ≤ Real.sinh t := by
    have p := Real.cosh_pos t
    have s := Real.sinh_pos_iff.mpr ht
    have hh : 1 ≤ (k.re * Real.cosh t)^2 := by
      rw [← sq_abs]; nlinarith
    apply (sq_le_sq₀ (by positivity) s.le).mp
    rw [mul_pow,sq_abs]
    rw [normSq_apply] at hk
    linarith [congrArg (fun r : ℝ => Real.cosh t^2*r) hk, Real.cosh_sq_sub_sinh_sq t]
  have high : 2 ≤ Real.sinh (a+b) * |k.im| := by
    have sp := Real.sinh_pos_iff.mpr (add_pos ha hb)
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow,sq_abs]
    rw [mul_pow] at bound
    norm_num
    exact bound
  rw [Real.sinh_add] at high
  linarith [mul_le_mul_of_nonneg_left (proj a ha u) (Real.sinh_pos_iff.mpr hb).le,
    mul_le_mul_of_nonneg_left (proj b hb v) (Real.sinh_pos_iff.mpr ha).le]

section
open Polar

theorem cay_tanh (u : ℝ) : cay I (axis u) = (Real.tanh u : ℂ) := by
  rw [axis_cay,Real.tanh_eq,ofReal_inj,two_mul,Real.exp_add,Real.exp_neg]
  field_simp

theorem tanh_inside (u : ℝ) : (Real.tanh u : ℂ) ∈ disk := by
  rw [← cay_tanh,inside]
  exact cay_disk (by simp) (axis_upper u)

/-- Put a chosen point of a closed geodesic over the disk origin
and orient its lift along the real diameter. -/
theorem disk_projection {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {C : Cover X} (g : ClosedGeodesic C) (s : ℝ) :
    ∃ p : ℂ → X, IsCoveringMap (disk.domRestrict p) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk ∧
      ∀ u : ℝ, p (Real.tanh u : ℂ) = g.path (s+u) := by
  let line : GeodesicLine := {
    point := fun t => g.liftLine.point (s+t)
    continuous := g.liftLine.continuous.comp (continuous_const.add continuous_id)
    upper := fun t => g.liftLine.upper _
    unitSpeed := by intro a b; rw [g.liftLine.unitSpeed, add_sub_add_left_eq_sub] }
  obtain ⟨f,k,df,dk,hf,hk,L,R,onAxis,_⟩ := line_normalized line
  have hi : 0 < I.im := by simp
  have hf' : MapsTo (uncay I) disk halfPlane := fun _ h => uncay_upper hi (inside.mp h)
  have hk' : MapsTo (cay I) halfPlane disk := fun _ h => inside.mpr (cay_disk hi h)
  have df' : DifferentiableOn ℂ (uncay I) disk := by
    have h : ∀ z ∈ disk, 1-z ≠ 0 := fun _ hz => disk_denom (inside.mp hz)
    unfold uncay
    fun_prop (disch := assumption)
  have dk' : DifferentiableOn ℂ (cay I) halfPlane := by
    have h : ∀ z ∈ halfPlane, z - conj I ≠ 0 := fun _ hz => away_conj hi hz
    unfold cay
    fun_prop (disch := assumption)
  let e : disk ≃ₜ ↥halfPlane := {
    toFun := fun z => ⟨f (uncay I z), hf (hf' z.property)⟩
    invFun := fun z => ⟨cay I (k z), hk' (hk z.property)⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change cay I (k (f (uncay I z))) = z.val
      rw [L (hf' z.property),cay_uncay hi (inside.mp z.property)]
    right_inv := by
      intro z
      apply Subtype.ext
      change f (uncay I (cay I (k z))) = z.val
      rw [uncay_cay hi (hk z.property),R z.property]
    continuous_toFun := ((df.continuousOn.comp df'.continuousOn hf').domRestrict.subtype_mk _)
    continuous_invFun := ((dk'.continuousOn.comp dk.continuousOn hk).domRestrict.subtype_mk _) }
  refine ⟨C.proj ∘ f ∘ uncay I,C.covering.comp_homeomorph e,
    (C.holomorphic.comp df.mdifferentiableOn hf).comp df'.mdifferentiableOn hf', ?_⟩
  intro u
  rw [Function.comp_apply,Function.comp_apply,← cay_tanh,uncay_cay hi (axis_upper u),onAxis]
  rfl


theorem disk_inverse {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p : ℂ → X}
    (cover : IsCoveringMap (disk.domRestrict p))
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk) (z : ℂ) (hz : z ∈ disk) :
    ∃ b : X → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b (p z) ∧ ∀ᶠ w in 𝓝 z, b (p w) = w := by
  let a := chartAt ℂ (p z)
  have ax : p z ∈ a.source := mem_chart_source _ _
  have an := analytic_at_chart (show IsOpen disk from Metric.isOpen_ball) hp hz (p z) ax
  obtain ⟨V,vo,vz,inj⟩ := cover.isLocalHomeomorph.isLocallyInjective ⟨z,hz⟩
  have openV := (show IsOpen disk from Metric.isOpen_ball).isOpenMap_subtypeVal _ vo
  have near := (hp.mdifferentiableAt ((show IsOpen disk from Metric.isOpen_ball).mem_nhds hz)).continuousAt.eventually
    (a.open_source.mem_nhds ax)
  have nz : deriv (a ∘ p) z ≠ 0 := by
    apply SphereQuadratic.derivative_of_injective an (inter_mem
      (openV.mem_nhds (mem_image_of_mem _ vz)) near)
    rintro _ ⟨⟨v,hv,rfl⟩,ha⟩ _ ⟨⟨w,hw,rfl⟩,hb⟩ e
    exact congrArg Subtype.val (inj hv hw (a.injOn ha hb e))
  let d := an.hasStrictDerivAt
  let b := HasStrictDerivAt.localInverse _ _ _ d nz
  refine ⟨b ∘ a,?_,d.eventually_left_inverse nz⟩
  have da := mdifferentiable_chart (I := 𝓘(ℂ)) (p z)
  have db : DifferentiableAt ℂ b (a (p z)) := (d.to_localInverse nz).hasDerivAt.differentiableAt
  exact (mdifferentiableAt_iff_differentiableAt.mpr db).comp _ (da.mdifferentiableAt ax)


theorem disk_lift {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p q : ℂ → X}
    (cover : IsCoveringMap (disk.domRestrict p))
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk)
    (hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q disk)
    (eq0 : p 0 = q 0) :
    ∃ v : ℂ → ℂ, MapsTo v disk disk ∧ DifferentiableOn ℂ v disk ∧
      v 0 = 0 ∧ ∀ z ∈ disk, p (v z) = q z := by
  classical
  have op : IsOpen disk := Metric.isOpen_ball
  let : ContractibleSpace disk := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,origin⟩
  let := op.locallyPathConnectedSpace
  let u : ContinuousMap disk X := ⟨_, hq.continuousOn.domRestrict⟩
  obtain ⟨F, ⟨start, lift⟩, _⟩ :=
    cover.existsUnique_continuousMap_lifts u ⟨0,origin⟩ ⟨0,origin⟩ eq0
  have check (z : disk) : p (F z) = q z := congrFun lift z
  let v := fun z : ℂ => if hz : z ∈ disk then (F ⟨z,hz⟩).val else 0
  have eq (z : ℂ) (hz : z ∈ disk) : v z = (F ⟨z,hz⟩).val := dite_eq_left hz
  have into : MapsTo v disk disk := fun z hz => (eq z hz).symm ▸ (F ⟨z,hz⟩).property
  have lifts (z : ℂ) (hz : z ∈ disk) : p (v z) = q z := (congrArg _ (eq z hz)).trans (check _)
  refine ⟨v,into,?_, (eq _ origin).trans (congrArg Subtype.val start), lifts⟩
  have cv : ContinuousOn v disk := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtypeVal.comp F.continuous).congr (fun z => (eq z z.property).symm)
  apply mdifferentiableOn_iff_differentiableOn.mp
  intro z hz
  have nh := op.mem_nhds hz
  obtain ⟨b, db, inv⟩ := disk_inverse cover hp _ (into hz)
  rw [lifts z hz] at db
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (db.comp z (hq.mdifferentiableAt nh)).congr_of_eventuallyEq
  filter_upwards [nh, (cv.continuousAt nh).eventually inv] with w hw ih
  rw [Function.comp_apply, ← lifts _ hw, ih]

/-- Two holomorphic disk covers agreeing at the origin differ by a
rotation. Lifts in opposite directions give equality in Schwarz's lemma. -/
theorem disk_rotation {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p q : ℂ → X}
    (cp : IsCoveringMap (disk.domRestrict p))
    (cq : IsCoveringMap (disk.domRestrict q))
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk)
    (hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q disk)
    (eq0 : p 0 = q 0) :
    ∃ w : ℂ, normSq w = 1 ∧ ∀ z ∈ disk, p (w*z) = q z := by
  obtain ⟨v,mv,dv,v0,vp⟩ := disk_lift cp hp hq eq0
  obtain ⟨u,mu,du,u0,uq⟩ := disk_lift cq hq hp eq0.symm
  let : ContractibleSpace disk := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,origin⟩
  let f : disk → disk := fun z => ⟨u (v z),mu (mv z.property)⟩
  have fi : f = id := by
    apply cq.eq_of_comp_eq ((du.continuousOn.comp dv.continuousOn mv).domRestrict.subtype_mk _)
      continuous_id _ (⟨0,origin⟩ : disk)
    · apply Subtype.ext
      change u (v 0) = 0
      rw [v0,u0]
    · funext z
      exact (uq _ (mv z.property)).trans (vp _ z.property)
  have inv (z : ℂ) (hz : z ∈ disk) : u (v z) = z :=
    congrArg Subtype.val (congrFun fi ⟨z,hz⟩)
  have rv : MapsTo v disk (Metric.closedBall 0 1) :=
    fun _ hz => Metric.ball_subset_closedBall (mv hz)
  have ru : MapsTo u disk (Metric.closedBall 0 1) :=
    fun _ hz => Metric.ball_subset_closedBall (mu hz)
  have norm (z : ℂ) (hz : z ∈ disk) : ‖v z‖ = ‖z‖ := by
    apply le_antisymm (norm_le_norm_of_mapsTo_ball dv rv v0 (mem_ball_zero_iff.mp hz))
    have cmp := norm_le_norm_of_mapsTo_ball du ru u0 (mem_ball_zero_iff.mp (mv hz))
    rwa [inv _ hz] at cmp
  let z : ℂ := 1/2
  have hz : z ∈ disk := by rw [disk,mem_ball_zero_iff]; norm_num [z]
  have nz : z ≠ 0 := by norm_num [z]
  have sharp : ‖dslope v 0 z‖ = 1 / (1:ℝ) := by
    rw [dslope_of_ne _ nz,slope_def_module, v0, sub_zero, sub_zero, norm_smul, norm_inv,
      norm _ hz,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz),div_one]
  have aff := affine_of_mapsTo_ball_of_norm_dslope_eq_div dv
    (show MapsTo v disk (Metric.closedBall (v 0) 1) by rwa [v0]) hz sharp
  refine ⟨dslope v 0 z,by rw [← Complex.sq_norm,sharp];norm_num,?_⟩
  intro a ha
  have H : v a = v 0 + (a - 0) • dslope v 0 z := aff ha
  rw [v0,zero_add,sub_zero,smul_eq_mul,mul_comm] at H
  rw [← H,vp _ ha]

/-- Center a single disk cover at the common base point. In these
coordinates the two lifted geodesics are oriented diameters. -/
theorem based {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {C : Cover X} (g h : ClosedGeodesic C)
    (s t : ℝ) (base : g.path s = h.path t) :
    ∃ (p : ℂ → X) (w : ℂ), IsCoveringMap (disk.domRestrict p) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk ∧ normSq w = 1 ∧
      (∀ u : ℝ, p (Real.tanh u : ℂ) = g.path (s+u)) ∧
      ∀ u : ℝ, p (w * (Real.tanh u : ℂ)) = h.path (t+u) := by
  obtain ⟨p,cp,hp,pg⟩ := disk_projection g s
  obtain ⟨q,cq,hq,qh⟩ := disk_projection h t
  have eq0 : p 0 = q 0 := by
    simpa using ((pg 0).trans ((by simpa using base : g.path (s+0) = h.path (t+0)).trans (qh 0).symm))
  obtain ⟨w,hw,h⟩ := disk_rotation cp cq hp hq eq0
  exact ⟨p,w,cp,hp,hw,pg,fun u => (h _ (tanh_inside u)).trans (qh u)⟩

end


/-- A transverse pair of oriented germs has two possible permutations
on return. Fixed germs give intersecting axes. Exchanged germs are
controlled by the positive trace gap. -/
theorem product_bound {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {C : Cover X}
    (g h : ClosedGeodesic C) (s t a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (base : g.path s = h.path t)
    (forward : ∃ u : ℝ, g.path (s + u) ≠ h.path (t + u))
    (backward : ∃ u : ℝ, g.path (s + u) ≠ h.path (t - u))
    (returns : ({fun u => g.path (s + a + u), fun u => h.path (t + b + u)} : Set (ℝ → X)) =
      {fun u => g.path (s + u), fun u => h.path (t + u)}) :
    1 ≤ Real.sinh a * Real.sinh b := by
  obtain ⟨p,w,cov,hp,hw,pg,ph⟩ := based g h s t base
  have ni : w.im ≠ 0 := by
    intro ne
    have eq := hw
    rw [normSq_apply,ne] at eq
    have r : w.re = 1 ∨ w.re = -1 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      nlinarith
    rcases r with r|r
    · obtain ⟨u,h⟩ := forward
      apply h
      rw [← pg,← ph,show w = 1 by exact Complex.ext r ne,one_mul]
    · obtain ⟨u,h⟩ := backward
      apply h
      rw [← pg,sub_eq_add_neg,← ph,show w = -1 by apply Complex.ext <;> simp [r,ne],
        Real.tanh_neg,ofReal_neg,neg_one_mul,neg_neg]
  have one : normSq 1 = 1 := map_one _
  rcases Set.pair_eq_pair_iff.mp returns with ⟨ga,hb'⟩ | ⟨ga,hb'⟩
  · have m : Deck p (turn a 1 1) := by
      apply turn_deck hp a one one
      intro r
      rw [one_pow,one_mul,one_mul,one_mul,pg,pg,← add_assoc]
      exact congrFun ga r
    have n : Deck p (turn b 1 w) := by
      apply turn_deck hp b one hw
      intro r
      rw [one_pow,one_mul,ph,ph,← add_assoc]
      exact congrFun hb' r
    have bd := ((m.mul n).mul (n.mul m).inv).trace cov
    rw [comm_trace m.1 n.1,fixed_gap a b w hw] at bd
    have apos := Real.sinh_pos_iff.mpr ha
    have bpos := Real.sinh_pos_iff.mpr hb
    have pos := mul_pos apos bpos
    have hmul := sq_pos_of_ne_zero (mul_ne_zero pos.ne' ni)
    have lo : 1 ≤ (Real.sinh a * Real.sinh b * w.im)^2 := by
      rcases le_abs.mp bd with h|h <;> linarith
    have hi : w.im^2 ≤ 1 := by rw [normSq_apply] at hw; nlinarith [sq_nonneg w.re]
    rw [mul_pow] at lo
    nlinarith [mul_le_of_le_one_right (sq_nonneg (Real.sinh a * Real.sinh b)) hi]
  · obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    subst w
    have nk : normSq k = 1 := by
      rw [map_pow] at hw
      exact (sq_eq_sq₀ (normSq_nonneg k) zero_le_one).mp (by rw [hw,one_pow])
    have kc : normSq (conj k) = 1 := by rwa [normSq_conj]
    have m : Deck p (turn a (conj k) (k^2)) := by
      apply turn_deck hp a kc hw
      intro r
      rw [← mul_pow,mul_comm (conj k),mul_conj,nk,ofReal_one,one_pow,one_mul,
        pg,ph,← add_assoc]
      exact congrFun ga r
    have n : Deck p (turn b k 1) := by
      apply turn_deck hp b nk one
      intro r
      rw [mul_one,one_mul,ph,pg,← add_assoc]
      exact congrFun hb' r
    have a1 := m.trace cov
    have b1 := n.trace cov
    simp only [tr,turn,mul_re,conj_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at a1 b1
    have kn : k.im ≠ 0 := by
      intro he
      exact ni (by rw [sq,mul_im,he];ring)
    apply exchanged_estimate a b k ha hb nk a1 b1
    rw [← exchanged_gap a b k nk]
    apply no_small_gap cov m n
    rw [exchanged_gap a b k nk]
    exact sq_pos_of_ne_zero (mul_ne_zero (Real.sinh_pos_iff.mpr (add_pos ha hb)).ne' kn)

end Surface.Collar.Holonomy
end
