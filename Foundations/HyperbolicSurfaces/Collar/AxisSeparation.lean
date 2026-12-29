/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.AxisInvariant

@[expose] public section
/-! # Separation of lifts of simple closed geodesics

An ideal endpoint in common forces equality of the axes. Conjugating
by powers of one translation would otherwise contradict local injectivity
of the covering. For separated axes use non-crossing of translates
of a single lift, then the trace bound for the product of two deck
translations. This also works for different lifts of the same geodesic. -/

open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Collar.Holonomy
open Complex U Polar
namespace Bands

variable {X : Type} [TopologicalSpace X] {p q : ℂ → X} {m : U}

/-- Elements preserving a common ideal endpoint can be conjugated by a
translation so that their off-axis parameter shrinks geometrically. -/
def skew (a b e x : ℝ) : U := ⟨⟨a,x⟩,⟨b,e*x⟩⟩

theorem scale (a b e x t : ℝ) (he : e = 1 ∨ e = -1) :
    (A (e*t) * skew a b e x) * A (-(e*t)) =
      skew a b e (Real.exp (-2*t)*x) := by
  let u := A (e*t)
  let n := skew a b e x
  let v := A (-(e*t))
  change U.mk ((u.a*n.a + u.b*conj n.b)*v.a + (u.a*n.b + u.b*conj n.a)*conj v.b)
    ((u.a*n.a + u.b*conj n.b)*v.b + (u.a*n.b + u.b*conj n.a)*conj v.a) = _
  have ex : Real.exp (-2*t) = (Real.cosh t - Real.sinh t)^2 := by
    rw [Real.cosh_sub_sinh, pow_two,← Real.exp_add]; congr 1;ring
  rw [ex]
  rcases he with rfl|rfl <;>
    simp only [u,n,v,skew,A,one_mul,neg_one_mul,neg_neg,Real.cosh_neg,Real.sinh_neg,
      ofReal_neg,conj_ofReal,map_neg,U.mk.injEq] <;>
    constructor <;> apply Complex.ext <;>
    simp only [add_re,mul_re,mul_im,add_im,neg_im,neg_re,conj_im,conj_re,ofReal_im,ofReal_re]
    <;> first | ring1 | linear_combination a * (Real.cosh_sq_sub_sinh_sq t)
              | linear_combination b * (Real.cosh_sq_sub_sinh_sq t)

theorem deck_rigid {l : ℝ} (hl : 0 < l) (d : Deck p (A l))
    (cov : IsCoveringMap (disk.domRestrict p)) (e : Deck p m) (r : R m = 1) :
    m.a.im = 0 := by
  let a := m.a.re
  let b := m.b.re
  let x := m.a.im
  have v := e.1
  rw [valid,normSq_apply,normSq_apply] at v
  unfold R at r
  have ab : a^2-b^2 = 1 := by unfold a b; linarith
  have an : a ≠ 0 := fun ha => by rw [ha] at ab; nlinarith
  have sq : m.b.im^2 = x^2 := by unfold x; linarith
  obtain ⟨ε,he,bim⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ m.b.im = ε*x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact ⟨1,Or.inl rfl,by rwa [one_mul]⟩
    · exact ⟨-1,Or.inr rfl,by rwa [neg_one_mul]⟩
  have shift : Deck p (A (ε*l)) := by
    rcases he with h|h
    · rwa [h,one_mul]
    · rw [h,neg_one_mul,← A_inv];exact d.inv
  let w := Real.exp (-2*l)
  have wp : 0 < w := Real.exp_pos _
  let y (n : ℕ) := w^n*x
  let u (n : ℕ) := skew a b ε (y n)
  have dk (n : ℕ) : Deck p (u n) := by
    induction n with
    | zero =>
      have eq : u 0 = m := by simp [u,skew,a,b,y,x,← show m.b.im = ε*m.a.im from bim]
      rwa [eq]
    | succ n ih =>
      have h := (shift.mul ih).mul shift.inv
      rw [A_inv,show u n = skew a b ε (y n) from rfl,scale _ _ _ _ _ he] at h
      simpa only [u,y,pow_succ',mul_assoc,w] using h
  let z (t : ℝ) := (⟨b,ε*t⟩ : ℂ) / conj (⟨a,t⟩ : ℂ)
  have zero (n : ℕ) : (u n).act 0 = z (y n) := by simp only [u,z,skew,act,den,mul_zero,zero_add]
  have mem (n : ℕ) : z (y n) ∈ disk := (zero n) ▸ maps (dk n).1 origin
  have z0 : z 0 ∈ disk := by
    rw [inside,show z 0 = _ from rfl,normSq_div,normSq_conj,normSq_apply,normSq_apply]
    apply (div_lt_one (by nlinarith)).mpr
    nlinarith
  have ty : Tendsto y atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one wp.le
      (show w < 1 from Real.exp_lt_one_iff.mpr (by linarith))).mul_const x
    simpa only [zero_mul] using h
  have tc : ContinuousAt z 0 := by
    have ne : conj (⟨a,0⟩ : ℂ) ≠ 0 := fun h => an (congrArg Complex.re h)
    have mk (a : ℝ) : Continuous (fun b : ℝ => (⟨a,b⟩ : ℂ)) := by
      have eq : (fun b : ℝ => (⟨a,b⟩ : ℂ)) = (fun b : ℝ => (a:ℂ)+b*I) := by
        funext t; apply Complex.ext <;> simp
      rw [eq]; fun_prop
    exact ((mk b).comp (continuous_const.mul continuous_id)).continuousAt.div
      (continuous_star.comp (mk a)).continuousAt ne
  let zs (n : ℕ) : disk := ⟨_,mem n⟩
  let t : disk := ⟨_,z0⟩
  have tt : Tendsto zs atTop (𝓝 t) := tendsto_subtype_rng.mpr (tc.tendsto.comp ty)
  obtain ⟨S,op,ht,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective t
  obtain ⟨n,hn,hn'⟩ := ((tt.eventually (op.eventually_mem ht)).and
    ((tt.comp (tendsto_add_atTop_nat 1)).eventually (op.eventually_mem ht))).exists
  have eq : z (y n) = z (y (n+1)) := by
    have h (j : ℕ) : disk.domRestrict p (zs j) = p 0 := by
      change p (z (y j)) = _
      rw [← zero,(dk j).2 _ origin]
    exact congrArg Subtype.val (inj hn hn' ((h _).trans (h _).symm))
  have ne (j : ℕ) : conj (⟨a,y j⟩ : ℂ) ≠ 0 := fun h => an (congrArg Complex.re h)
  have im := congrArg Complex.im ((div_eq_div_iff (ne n) (ne (n+1))).mp eq)
  simp only [mul_im,conj_im,conj_re] at im
  have f : (ε*a+b)*(y n-y (n+1)) = 0 := by linarith
  have ce : ε*a+b ≠ 0 := by
    intro h
    rcases he with h'|h'
    · rw [h',one_mul] at h
      rw [show b = -a by linarith] at ab
      linarith
    · rw [h',neg_one_mul] at h
      rw [show b = a by linarith] at ab
      linarith
  have eq' := (mul_eq_zero.mp f).resolve_left ce
  have ef : (1-w)*w^n*x = 0 := by unfold y at eq'; rw [pow_succ] at eq'; linarith
  have ll : w < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact (mul_eq_zero.mp ef).resolve_left (mul_pos (sub_pos.mpr ll) (pow_pos wp n)).ne'


/-- If the two projected periods share an endpoint, discreteness of
the covering forces the axes themselves to meet. -/
theorem meet_weak {l k : ℝ} (hl : 0 < l) (hk : 0 < k) (d : Deck p (A l))
    (d' : Deck q (A k)) (cov : IsCoveringMap (disk.domRestrict p))
    (e : Bridge p q m) (r : R m ^ 2 ≤ 1) :
    ∃ t s : ℝ, m.act ↑(Real.tanh t) = ↑(Real.tanh s) := by
  rcases r.eq_or_lt with h|h
  · have r' : R (along m k) = 1 := by rw [R_along e.1, h];ring
    have a := deck_rigid hl d cov (transfer e d') r'
    rw [along_ai, mul_eq_zero, or_iff_left (Real.sinh_pos_iff.mpr hk).ne', neg_eq_zero] at a
    have z : Y (m⁻¹.act 0) = 0 := by
      rw [Y_act (inv_valid e.1) origin,a]
      simp [Y,Xc]
    obtain ⟨t,ht⟩ := Y_zero (maps (inv_valid e.1) origin) z
    exact ⟨t,0,by rw [← ht,inv_act e.1 origin];simp⟩
  · exact intersects e.1 h

theorem preserves {n : U} (cov : IsCoveringMap (disk.domRestrict p))
    (u : Bridge p q m) (v : Bridge p q n) {z : ℂ} (hz : z ∈ disk)
    (eq : m.act z = n.act z) : ∀ w ∈ disk, m.act w = n.act w := by
  let f : disk → disk := fun w => ⟨_,maps u.1 w.property⟩
  let g : disk → disk := fun w => ⟨_,maps v.1 w.property⟩
  have cf : Continuous f := (Deck.hol u.1).continuousOn.domRestrict.subtype_mk _
  have cg : Continuous g := (Deck.hol v.1).continuousOn.domRestrict.subtype_mk _
  let : ContractibleSpace disk := (convex_ball (0:ℂ) (1:ℝ)).contractibleSpace ⟨_,origin⟩
  have h : f = g := cov.eq_of_comp_eq cf cg
    (funext fun w => (u.2 _ w.property).trans (v.2 _ w.property).symm) ⟨z,hz⟩ (Subtype.ext eq)
  exact fun w hw => congrArg Subtype.val (congrFun h ⟨w,hw⟩)

theorem congr_axis (v : m.valid) {u : ℝ}
    (e : ∀ z ∈ disk, m.act z = (A u).act z) : R m ^ 2 = 1 := by
  have h (t : ℝ) : P m * Tc (Real.tanh t) + Q m * Xc (Real.tanh t) = 0 := by
    have a := Y_act v (tanh_inside t)
    rw [e _ (tanh_inside t),A_line] at a
    simpa only [Y,ofReal_im,mul_zero,zero_div,zero_add,eq_comm] using a
  have hp : P m = 0 := by simpa [Tc,Xc] using h 0
  have u' := h 1
  rw [hp,zero_mul,zero_add] at u'
  have xx : Xc (Real.tanh 1) ≠ 0 := by
    rw [Xc,ofReal_re,Real.tanh_eq_sinh_div_cosh]
    have hp' : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
    have hd : 0 < Real.cosh 1 := Real.cosh_pos _
    have he := (sub_pos.mpr (inside.mp (tanh_inside 1))).ne'
    rw [Real.tanh_eq_sinh_div_cosh] at he
    exact div_ne_zero (by positivity) he
  have hq := (mul_eq_zero.mp u').resolve_right xx
  simpa only [hp,hq,zero_pow (by decide : 2 ≠ 0),add_zero] using R_id v


variable [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {C : Cover X} {g h : ClosedGeodesic C}

structure AxisCover (g : ClosedGeodesic C) (p : ℂ → X) : Prop where
  cov : IsCoveringMap (disk.domRestrict p)
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk
  line : ∀ t : ℝ, p (Real.tanh t : ℂ) = g.path t
  simple : g.Simple

theorem AxisCover.shift (u : AxisCover g p) {t : ℝ} (per : Function.Periodic g.path t) :
    Deck p (A t) := by
  apply A_deck u.hol
  intro s
  exact (u.line _).trans ((per s).trans (u.line _).symm)

theorem AxisCover.transl (u : AxisCover g p) : Deck p (A g.length) :=
  u.shift g.periodic

set_option maxHeartbeats 900000 in
theorem AxisCover.coincide (u : AxisCover g p) (e : Deck p m) {t s : ℝ}
    (hit : m.act ↑(Real.tanh t) = ↑(Real.tanh s)) :
    ∃ j : ℤ, ∀ z ∈ disk, m.act z = (A (j*g.length)).act z := by
  have eq : g.path s = g.path t := by
    exact (u.line s).symm.trans ((congrArg p hit.symm).trans ((e.2 _ (tanh_inside t)).trans (u.line t)))
  obtain ⟨a,ha,_⟩ := existsUnique_sub_zsmul_mem_Ico g.pos s 0
  obtain ⟨b,hb,_⟩ := existsUnique_sub_zsmul_mem_Ico g.pos t 0
  rw [zero_add] at ha hb
  have per : Function.Periodic g.path g.length := g.periodic
  have same := u.simple ha hb ((per.sub_zsmul_eq a).trans (eq.trans (per.sub_zsmul_eq b).symm))
  rw [zsmul_eq_mul,zsmul_eq_mul] at same
  have f : ((a-b:ℤ):ℝ)*g.length + t = s := by rw [Int.cast_sub]; linarith
  have d := u.shift (per.zsmul (a-b))
  rw [zsmul_eq_mul] at d
  have d' : Bridge p p (A (((a-b:ℤ):ℝ)*g.length)) := ⟨d.1,d.2⟩
  have e' : Bridge p p m := ⟨e.1,e.2⟩
  refine ⟨a-b, preserves u.cov e' d' (tanh_inside t) ?_⟩
  rw [hit,A_line,f]

theorem AxisCover.non_crossing (u : AxisCover g p) (e : Deck p m) : 1 ≤ R m ^ 2 := by
  by_contra! h
  obtain ⟨t,s,hit⟩ := intersects e.1 h
  obtain ⟨j,eq⟩ := u.coincide e hit
  exact h.ne (congr_axis e.1 eq)

/-- The translate of a lifted axis by the other period cannot cross
the first lift. This gives the one-sided collar estimate. -/
theorem one_bound (u : AxisCover g p) (w : AxisCover h q)
    (e : Bridge p q m) (lt : 1 < R m ^ 2) :
    Real.cosh h.length ≤ |R m| * Real.sinh h.length := by
  have b := u.non_crossing (transfer e w.transl)
  rw [R_along e.1] at b
  have pos := Real.sinh_pos_iff.mpr h.pos
  have hh := mul_pos (sub_pos.mpr lt) (sq_pos_of_pos pos)
  have le : 1 ≤ (R m ^ 2 - 1) * Real.sinh h.length ^ 2 := by
    by_contra! low
    nlinarith only [b, mul_pos hh (sub_pos.mpr low)]
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) pos.le)
  rw [Real.cosh_sq,mul_pow,sq_abs]
  linarith

theorem trace_lower (u : AxisCover g p) (w : AxisCover h q) (e : Bridge p q m) :
    1 ≤ |Real.cosh g.length * Real.cosh h.length -
      |R m| * Real.sinh g.length * Real.sinh h.length| := by
  have rot := transfer e w.transl
  rcases le_total 0 (R m) with hp|hn
  · have D := u.transl.inv
    rw [A_inv] at D
    have b := (D.mul rot).trace u.cov
    rw [trace_along e.1, Real.cosh_neg,Real.sinh_neg] at b
    rw [abs_of_nonneg hp,sub_eq_add_neg]
    rwa [mul_neg,neg_mul] at b
  · have b := (u.transl.mul rot).trace u.cov
    rw [trace_along e.1] at b
    rwa [abs_of_nonpos hn,neg_mul,neg_mul,sub_neg_eq_add]

theorem half_upper {l k r : ℝ} (hl : 0 < l) (hk : 0 < k) (le : l ≤ k)
    (lo : Real.cosh l ≤ r * Real.sinh l) :
    Real.cosh l * Real.cosh k - r * Real.sinh l * Real.sinh k < 1 := by
  have exp : Real.cosh l * Real.exp (-k) < 1 := by
    have e : Real.cosh l < Real.exp k := by
      have := Real.exp_le_exp.mpr le
      linarith [Real.cosh_add_sinh l, Real.sinh_pos_iff.mpr hl]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos k)).mpr e
  rw [← Real.cosh_sub_sinh k] at exp
  linarith [mul_le_mul_of_nonneg_right lo (Real.sinh_pos_iff.mpr hk).le]

theorem both_bound (u : AxisCover g p) (w : AxisCover h q)
    (e : Bridge p q m) (lt : 1 < R m ^ 2) :
    Real.cosh (2*eta g.length+2*eta h.length) ≤ |R m| := by
  have left := one_bound w u (reverse e) (by rwa [R_inv])
  rw [R_inv] at left
  have up : Real.cosh g.length * Real.cosh h.length -
      |R m| * Real.sinh g.length * Real.sinh h.length < 1 := by
    rcases le_total g.length h.length with h'|h'
    · exact half_upper g.pos h.pos h' left
    · linarith [half_upper h.pos g.pos h' (one_bound u w e lt)]
  have lo := (le_abs.mp (trace_lower u w e)).resolve_left up.not_ge
  obtain ⟨_,gs,gc⟩ := eta_formulas g.pos
  obtain ⟨_,hs,hc⟩ := eta_formulas h.pos
  apply (mul_le_mul_iff_left₀ (Real.sinh_pos_iff.mpr g.pos)).mp
  apply (mul_le_mul_iff_left₀ (Real.sinh_pos_iff.mpr h.pos)).mp
  rw [Real.cosh_add]
  have eq : (Real.cosh (2*eta g.length)*Real.cosh (2*eta h.length) +
      Real.sinh (2*eta g.length)*Real.sinh (2*eta h.length)) *
      Real.sinh g.length * Real.sinh h.length =
      Real.cosh g.length * Real.cosh h.length + 1 := by
    conv => rhs; rw [← gc,← hc]
    linear_combination (Real.sinh (2*eta h.length)*Real.sinh h.length)*gs + hs
  linarith

end Bands
end Surface.Collar.Holonomy
end
