/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.SphereCore
public import Foundations.HyperbolicSurfaces.Collar.AffineDeck
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open HyperbolicSurface.Representatives
/-! # Fixed endpoints and lifts of simple circles

The geometric axis construction works in affine coordinates for the
PSL(2,R) action, after the normal form in AffineDeck. The lifted original
curve is periodic up to the same deck transformation.
-/
open Set Function Filter Topology
open scoped Manifold ContDiff OnePoint
noncomputable section
namespace Surface.Collar
open Curves Polar Complex
namespace AffineMonodromy

/-- The ideal boundary action of a real affine transformation,
extended to the point at infinity. -/
def extended (a b : ℝ) : OnePoint ℂ → OnePoint ℂ
  | ∞ => ∞
  | (z : ℂ) => (((a:ℂ)*z+b : ℂ) : OnePoint ℂ)

/-- The two fixed points when the positive affine multiplier is nonunit. -/
theorem fixed_points {a b : ℝ} (ne : a ≠ 1) (x : OnePoint ℂ) :
    extended a b x = x ↔ x = (∞ : OnePoint ℂ) ∨ x = (((b/(1-a) : ℝ):ℂ) : OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => simp [extended]
  | coe z =>
    simp only [extended,OnePoint.coe_ne_infty,false_or,OnePoint.coe_injective.eq_iff]
    have d : (1:ℂ)-(a:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne.symm)
    constructor
    · intro h
      push_cast
      apply (eq_div_iff d).mpr
      linear_combination -h
    · intro h
      push_cast at h
      have e := (eq_div_iff d).mp h
      linear_combination -e

/-- The unit-speed vertical axis passes through the finite fixed point. -/
theorem vertical_axis_range (c : ℝ) :
    range (fun t : ℝ => axis t + (c:ℂ)) =
      {z : ℂ | z ∈ halfPlane ∧ z.re = c} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨by simpa [halfPlane] using axis_upper t,by simp only [axis,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_self,zero_add]⟩
  · rintro ⟨hu,hr⟩
    refine ⟨Real.log z.im / 2,?_⟩
    apply Complex.ext
    · simpa only [axis,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_self,zero_add] using hr.symm
    · have hp : 0 < z.im := hu
      simp only [axis,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add,add_zero,show 2 * (Real.log z.im / 2) = Real.log z.im by ring,Real.exp_log hp]

/-- Dividing by the positive dilation produces a genuine 1-periodic
function from any affine-equivariant lift. Its image is a compact subset
of the upper half-plane. -/
theorem affine_periodic_factor {a b : ℝ} (ha : 0 < a) (ne : a ≠ 1)
    (v : ℝ → ℂ) (cv : Continuous v) (hv : ∀ t, v t ∈ halfPlane)
    (step : ∀ t, v (t+1) = (a:ℂ)*v t+b) :
    ∃ W : ℝ → ℂ, Continuous W ∧ Periodic W 1 ∧
      (∀ t, W t ∈ halfPlane) ∧ IsCompact (range W) ∧
      ∀ t, v t = ((a^t : ℝ):ℂ)*W t + ((b/(1-a) : ℝ):ℂ) := by
  let c : ℝ := b/(1-a)
  have fixed : (a:ℂ)*(c:ℂ)+b = (c:ℂ) := by
    have e := div_mul_cancel₀ b (sub_ne_zero.mpr ne.symm)
    have e' : a*c + b = c := by dsimp [c] at *; linarith
    exact_mod_cast e'
  let W (t : ℝ) : ℂ := ((a^t : ℝ):ℂ)⁻¹ * (v t - (c:ℂ))
  have ha' (t : ℝ) : ((a^t : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha t).ne'
  have cw : Continuous W := (Complex.continuous_ofReal.comp
    (Real.continuous_const_rpow ha.ne')).inv₀ ha' |>.mul (cv.sub continuous_const)
  have fac (t : ℝ) : v t = ((a^t : ℝ):ℂ)*W t+(c:ℂ) := by
    dsimp [W]
    rw [← mul_assoc,mul_inv_cancel₀ (ha' t),one_mul,sub_add_cancel]
  have pw : Periodic W 1 := by
    intro t
    unfold W
    rw [step, Real.rpow_add ha,Real.rpow_one,Complex.ofReal_mul]
    have e : (a:ℂ)*v t+b-(c:ℂ) = (a:ℂ)*(v t-(c:ℂ)) := by
      linear_combination fixed
    rw [e]
    field_simp [ha' t,Complex.ofReal_ne_zero.mpr ha.ne']
  have wu (t : ℝ) : W t ∈ halfPlane := by
    have im := congrArg Complex.im (fac t)
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero] at im
    have p : 0 < (v t).im := hv t
    rw [im] at p
    exact pos_of_mul_pos_right p (Real.rpow_pos_of_pos ha t).le
  have ck : IsCompact (range W) := by
    have eq : range W = W '' Icc 0 1 := by
      apply Subset.antisymm
      · rintro _ ⟨t,rfl⟩
        obtain ⟨s,hs⟩ := covers_I pw t
        exact ⟨s,s.property,hs⟩
      · exact image_subset_range _ _
    rw [eq]
    exact isCompact_Icc.image cw
  exact ⟨W,cw,pw,wu,ck,fac⟩

/-- Every lift with an affine hyperbolic monodromy tends to its two
fixed points, not merely the straightened geodesic. The sign of log(a)
determines which endpoint is attracting. -/
theorem affine_lift_endpoints {a b : ℝ} (ha : 0 < a) (ne : a ≠ 1)
    (v : ℝ → ℂ) (cv : Continuous v) (hv : ∀ t, v t ∈ halfPlane)
    (step : ∀ t, v (t+1) = (a:ℂ)*v t+b) :
    (1 < a ∧ Tendsto (fun t => (v t : OnePoint ℂ)) atBot
        (𝓝 (((b/(1-a) : ℝ):ℂ) : OnePoint ℂ)) ∧
      Tendsto (fun t => (v t : OnePoint ℂ)) atTop (𝓝 (∞ : OnePoint ℂ))) ∨
    (a < 1 ∧ Tendsto (fun t => (v t : OnePoint ℂ)) atTop
        (𝓝 (((b/(1-a) : ℝ):ℂ) : OnePoint ℂ)) ∧
      Tendsto (fun t => (v t : OnePoint ℂ)) atBot (𝓝 (∞ : OnePoint ℂ))) := by
  obtain ⟨W,cw,pw,wu,ck,fac⟩ := affine_periodic_factor ha ne v cv hv step
  let c : ℂ := ((b/(1-a) : ℝ):ℂ)
  obtain ⟨B,bd⟩ := ck.isBounded.exists_norm_le
  obtain ⟨z,hz,hmin⟩ := ck.exists_isMinOn ⟨W 0,mem_range_self _⟩
    Complex.continuous_im.continuousOn
  obtain ⟨s,hs⟩ := hz
  have dpos : 0 < z.im := hs ▸ wu s
  have d (t : ℝ) : z.im ≤ (W t).im := hmin (mem_range_self t)
  have small (l : Filter ℝ) (h : Tendsto (fun t : ℝ => a^t) l (𝓝 0)) :
      Tendsto (fun t => (v t : OnePoint ℂ)) l (𝓝 (c : OnePoint ℂ)) := by
    apply (OnePoint.continuous_coe.tendsto c).comp
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun t => norm_nonneg _) (g := fun t => a^t * B)
      (fun t => ?_) (by simpa using h.mul_const B)
    rw [fac t,show ((b/(1-a) : ℝ):ℂ) = c from rfl,add_sub_cancel_right,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ha t)]
    exact mul_le_mul_of_nonneg_left (bd _ (mem_range_self t)) (Real.rpow_pos_of_pos ha t).le
  have large (l : Filter ℝ) (h : Tendsto (fun t : ℝ => a^t) l atTop) :
      Tendsto (fun t => (v t : OnePoint ℂ)) l (𝓝 (∞ : OnePoint ℂ)) := by
    apply OnePoint.tendsto_coe_infty.comp
    rw [Filter.coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f := fun t => a^t * z.im) ?_ (h.atTop_mul_const dpos)
    intro t
    have im := congrArg Complex.im (fac t)
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero] at im
    have hd := mul_le_mul_of_nonneg_left (d t) (Real.rpow_pos_of_pos ha t).le
    rw [← im] at hd
    exact hd.trans (Complex.im_le_norm (v t))
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact Or.inr ⟨lt,small _ (tendsto_rpow_atTop_of_base_lt_one a (by linarith) lt),
      large _ (tendsto_rpow_atBot_of_base_lt_one a ha lt)⟩
  · exact Or.inl ⟨gt,small _ (tendsto_rpow_atBot_of_base_gt_one a gt),
      large _ (tendsto_rpow_atTop_of_base_gt_one a gt)⟩

/-- Projection of a lifted simple loop is preserved by the deck period.
Any intersecting deck translate of the original lift is the same lift
with an integral shift in the parameter. -/
theorem lift_translate {Y : Type} [TopologicalSpace Y] {p : ℂ → Y}
    (cov : IsCoveringMap (Holonomy.disk.domRestrict p))
    (f : ℝ → Y) (hf : Simple f) (u : ℝ → Holonomy.disk) (cu : Continuous u)
    (pr : ∀ t, p (u t) = f t) {m : Holonomy.U} (deck : Holonomy.Deck p m)
    {s t : ℝ} (hit : m.act (u s) = u t) :
    ∃ n : ℤ, ∀ x : ℝ, m.act (u x) = u (x+n) := by
  have ft : f t = f s := (pr t).symm.trans ((congrArg p hit.symm).trans
    ((deck.2 _ (u s).property).trans (pr s)))
  obtain ⟨n,hn⟩ := hf.inj t s ft
  let A : ℝ → Holonomy.disk := fun x => ⟨m.act (u x),Holonomy.U.maps deck.1 (u x).property⟩
  let B : ℝ → Holonomy.disk := fun x => u (x+n)
  have ca : Continuous A := ((Holonomy.Deck.hol deck.1).continuousOn.comp_continuous
    (continuous_subtypeVal.comp cu) (fun x => (u x).property)).subtype_mk _
  have cb : Continuous B := cu.comp (continuous_id.add continuous_const)
  have eq : (Holonomy.disk.domRestrict p) ∘ A = (Holonomy.disk.domRestrict p) ∘ B := by
    funext x
    change p (m.act (u x)) = p (u (x+n))
    rw [deck.2 _ (u x).property,pr,pr]
    symm
    simpa only [zsmul_eq_mul,mul_one] using hf.period.zsmul n x
  have same : A s = B s := Subtype.ext (hit.trans (congrArg (fun r => (u r).val) hn))
  exact ⟨n,fun x => congrArg Subtype.val (congrFun (cov.eq_of_comp_eq ca cb eq s same) x)⟩

/-- The full lift of a simple loop and its image by a deck transformation
are either disjoint, or the deck transformation is an integral shift on the lift. -/
theorem lift_disjoint_or_shift {Y : Type} [TopologicalSpace Y] {p : ℂ → Y}
    (cov : IsCoveringMap (Holonomy.disk.domRestrict p))
    (f : ℝ → Y) (hf : Simple f) (u : ℝ → Holonomy.disk) (cu : Continuous u)
    (pr : ∀ t, p (u t) = f t) {m : Holonomy.U} (deck : Holonomy.Deck p m) :
    Disjoint (range (fun t => m.act (u t))) (range (fun t => (u t).val)) ∨
      ∃ n : ℤ, ∀ x : ℝ, m.act (u x) = u (x+n) := by
  by_cases d : Disjoint (range (fun t => m.act (u t))) (range (fun t => (u t).val))
  · exact Or.inl d
  · right
    obtain ⟨z,⟨s,hs⟩,⟨t,ht⟩⟩ := not_disjoint_iff.mp d
    exact lift_translate cov f hf u cu pr deck (hs.trans ht.symm)

/-- Lift a complete parameterized loop and choose its actual disk deck
transformation (the SU(1,1) model of PSL(2,R)). -/
theorem lifted_monodromy {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {p : ℂ → Y}
    (cov : IsCoveringMap (Holonomy.disk.domRestrict p))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p Holonomy.disk)
    (f : ℝ → Y) (cf : Continuous f) (per : Periodic f 1)
    (z : Holonomy.disk) (hz : p z = f 0) :
    ∃ (u : ContinuousMap ℝ Holonomy.disk) (m : Holonomy.U),
      Holonomy.Deck p m ∧ u 0 = z ∧ (∀ t, p (u t) = f t) ∧
      ∀ t : ℝ, m.act (u t) = u (t+1) := by
  obtain ⟨u,⟨h0,hp⟩,_⟩ := cov.existsUnique_continuousMap_lifts ⟨f,cf⟩ 0 z hz
  have pr (t : ℝ) : p (u t) = f t := congrFun hp t
  obtain ⟨m,deck,h1⟩ := Holonomy.same_fiber cov hol (u 1).property (u 0).property
    ((pr 1).trans (per.eq.trans (pr 0).symm))
  let A : ℝ → Holonomy.disk := fun x => ⟨m.act (u x),Holonomy.U.maps deck.1 (u x).property⟩
  let B : ℝ → Holonomy.disk := fun x => u (x+1)
  have ca : Continuous A := ((Holonomy.Deck.hol deck.1).continuousOn.comp_continuous
    (continuous_subtypeVal.comp u.continuous) (fun x => (u x).property)).subtype_mk _
  have cb : Continuous B := u.continuous.comp (continuous_id.add continuous_const)
  have eq : (Holonomy.disk.domRestrict p) ∘ A = (Holonomy.disk.domRestrict p) ∘ B := by
    funext t
    change p (m.act (u t)) = p (u (t+1))
    rw [deck.2 _ (u t).property,pr,pr,per]
  have same : A 0 = B 0 := by apply Subtype.ext; simpa [A,B] using h1
  exact ⟨u,m,deck,h0,pr,fun t => congrArg Subtype.val (congrFun (cov.eq_of_comp_eq ca cb eq 0 same) t)⟩

end AffineMonodromy
end Surface.Collar
end
