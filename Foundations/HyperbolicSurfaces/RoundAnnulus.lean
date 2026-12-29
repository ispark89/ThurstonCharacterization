/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.SphereStraighteningModels
public import Foundations.HyperbolicSurfaces.CyclicMaximum

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-! # Short curves from separated marked points

A round annulus whose inner and outer sides each contain two marks
gives a test cylinder. Its height controls the geodesic length of the
core in the marked sphere.
-/
open Surface Thurston Thurston.Sphere Set Function
open scoped Manifold OnePoint Thurston.Sphere
noncomputable section
namespace Surface
open Surface.Orientation

/-- The two pairs of marked points on opposite sides of a round circle
witness essentiality. The exterior disk is parametrized by inversion. -/
private theorem round_essential {P C : Set Y}
    (circle : Nonempty (C ≃ₜ Circle)) (avoids : Disjoint C P)
    {z w u : ℂ} (hz : (z : Y) ∈ P) (hw : (w : Y) ∈ P)
    (hu : (u : Y) ∈ P) (hi : (∞ : Y) ∈ P) (ne : w ≠ z)
    {r : ℝ} (hr : 0 < r) (near : ‖w-z‖ < r) (far : r < ‖u-z‖)
    (rim : ∀ a : ℂ, (a : Y) ∈ C → ‖a-z‖ = r) : EssentialCurve P C := by
  refine ⟨circle,avoids,?_⟩
  let A : Set Y := OnePoint.some '' Metric.ball z r
  have cA : IsPreconnected A :=
    (convex_ball z r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have dA : A ⊆ Cᶜ := by
    rintro _ ⟨a,ha,rfl⟩ h
    rw [Metric.mem_ball,dist_eq_norm] at ha
    exact ha.ne (rim a h)
  let v (a : ℂ) := (Homeomorph.addRight z).onePointCongr (fromNorth a)
  have cv : Continuous v := (Homeomorph.addRight z).onePointCongr.continuous.comp continuous_fromNorth
  have vz : v 0 = ∞ := by
    unfold v fromNorth
    rw [ite_eq_left rfl]
    rfl
  have vv (a : ℂ) (ha : a ≠ 0) : v a = ((a⁻¹+z : ℂ) : Y) := by
    unfold v fromNorth
    rw [ite_eq_right ha]
    rfl
  let B : Set Y := v '' Metric.ball 0 r⁻¹
  have cB : IsPreconnected B :=
    (convex_ball (0 : ℂ) r⁻¹).isPreconnected.image _ cv.continuousOn
  have binf : ∞ ∈ B := ⟨0,Metric.mem_ball_self (inv_pos.mpr hr),vz⟩
  have bfar (a : ℂ) (ha : r < ‖a-z‖) : (a : Y) ∈ B := by
    have p := hr.trans ha
    have n : a-z ≠ 0 := norm_pos_iff.mp p
    refine ⟨(a-z)⁻¹,?_,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,norm_inv]
      exact (inv_lt_inv₀ p hr).mpr ha
    · rw [vv _ (inv_ne_zero n),inv_inv,sub_add_cancel]
  have dB : B ⊆ Cᶜ := by
    rintro _ ⟨a,ha,rfl⟩ h
    by_cases e : a = 0
    · rw [e,vz] at h
      exact disjoint_left.mp avoids h hi
    rw [vv a e] at h
    have eq := rim _ h
    rw [add_sub_cancel_right,norm_inv] at eq
    rw [Metric.mem_ball,dist_zero_right,← eq,inv_inv] at ha
    exact lt_irrefl _ ha
  intro x hx
  by_cases h : x ∈ B
  · have sub := cB.subset_connectedComponentIn h dB
    exact ⟨u,hu,∞,hi,OnePoint.coe_ne_infty _,sub (bfar _ far),sub binf⟩
  obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show x ≠ ∞ from fun e => h (e.symm ▸ binf))
  have le := le_of_not_gt (mt (bfar a) h)
  have mem : (a : Y) ∈ closure A := by
    apply image_closure_subset_closure_image OnePoint.continuous_coe
    rw [closure_ball z hr.ne']
    exact mem_image_of_mem _ (by rwa [Metric.mem_closedBall,dist_eq_norm])
  have linked := cA.subset_closure (subset_insert (a : Y) A)
    (insert_subset mem subset_closure)
  have sub := linked.subset_connectedComponentIn (mem_insert _ _) (insert_subset hx dA)
  exact ⟨w,hw,z,hz,OnePoint.coe_injective.ne ne,
    sub (mem_insert_of_mem _ (mem_image_of_mem _ (by rwa [Metric.mem_ball,dist_eq_norm]))),
    sub (mem_insert_of_mem _ (mem_image_of_mem _ (Metric.mem_ball_self hr)))⟩

private def ringMap (z : ℂ) (r : ℝ) (t : ℂ) := z + r * Complex.exp (t * period)

private theorem ring_radius (z t : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖ringMap z r t - z‖ = r * Real.exp (-(2 * Real.pi * t.im)) := by
  rw [ringMap,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,Complex.norm_exp]
  congr 2
  simp [period]
  ring

private theorem ring_period (z : ℂ) (r : ℝ) (t : ℂ) : ringMap z r (t+1) = ringMap z r t := by
  rw [ringMap,ringMap,add_mul,one_mul,Complex.exp_periodic]

private theorem ring_simple (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Surface.Curves.Simple (fun t : ℝ => (ringMap z r t : Y)) := by
  refine ⟨OnePoint.continuous_coe.comp (by unfold ringMap; fun_prop),?_,?_⟩
  · intro t
    simp [ring_period]
  · intro s t e
    have eq := OnePoint.coe_injective e
    have rr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    obtain ⟨n,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ rr (add_left_cancel (a := z) eq))
    have nz : period ≠ 0 := by
      unfold period
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    refine ⟨n,Complex.ofReal_injective (mul_right_cancel₀ nz ?_)⟩
    rw [Complex.ofReal_add,Complex.ofReal_intCast,add_mul]
    exact h


variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- A mark-free round annulus with two labels on each side yields the
length bound π/(2H), in the normalization with curvature −4. -/
theorem short_of_ring (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) (fin : P.Finite) (hp : 3 ≤ P.ncard)
    (m : S ≃ₜ Y) (hm : PositiveMarking m) (z w u : ℂ)
    (hz : (z : Y) ∈ m '' P) (hw : (w : Y) ∈ m '' P)
    (hu : (u : Y) ∈ m '' P) (hi : (∞ : Y) ∈ m '' P) (ne : w ≠ z)
    (r H : ℝ) (hr : 0 < r) (hH : 0 < H)
    (near : ‖w-z‖ < r * Real.exp (-(Real.pi * H)))
    (far : r * Real.exp (Real.pi * H) < ‖u-z‖)
    (empty : ∀ a : ℂ, (a : Y) ∈ m '' P →
      ¬ (r * Real.exp (-(Real.pi*H)) < ‖a-z‖ ∧ ‖a-z‖ < r * Real.exp (Real.pi*H))) :
    ∃ C, EssentialCurve P C ∧
      geodesicLength (TeichmullerSpace.mk (hm.marked P)) C ≤ Real.pi / (2 * H) := by
  have av (t : ℂ) (ht : t ∈ strip H) : (ringMap z r t : Y) ∉ m '' P := by
    intro mem
    apply empty _ mem
    have lt := abs_lt.mp (show |t.im| < H/2 from ht)
    rw [ring_radius _ _ hr,mul_lt_mul_iff_right₀ hr,mul_lt_mul_iff_right₀ hr,
      Real.exp_lt_exp,Real.exp_lt_exp]
    exact ⟨by linarith [mul_lt_mul_of_pos_left lt.2 Real.pi_pos],
      by linarith [mul_lt_mul_of_pos_left lt.1 Real.pi_pos]⟩
  let D := range (fun s : ℝ => (ringMap z r s : Y))
  have simple := ring_simple z hr
  have hD : EssentialCurve (m '' P) D := by
    have pos := mul_pos Real.pi_pos hH
    refine round_essential simple.circle
      (simple.disjoint (fun t => av t (Collar.Strip.real hH t))) hz hw hu hi ne hr
      (near.trans_le ?_) (lt_of_le_of_lt ?_ far) ?_
    · exact mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos.le))
    · exact le_mul_of_one_le_right hr.le (Real.one_le_exp_iff.mpr pos.le)
    · rintro a ⟨s,h⟩
      rw [← OnePoint.coe_injective h,ring_radius _ _ hr]
      simp
  let C := m.symm '' D
  have hC : EssentialCurve P C := hD.image m.symm (m.toEquiv.symm_image_image P)
  let M := hm.marked P
  have rep : RepresentsCylinder M C false H := by
    refine ⟨hH,(OnePoint.some ∘ ringMap z r),?_,av,?_,simple.inj,?_,by simp⟩
    · have c := (mdifferentiable_chart («I» := 𝓘(ℂ)) ((0 : ℂ) : Y)).2
      rw [chart_coe] at c
      have d : Differentiable ℂ (ringMap z r) := by unfold ringMap; fun_prop
      exact c.comp d.mdifferentiable.mdifferentiableOn (fun t _ => by trivial)
    · intro t _
      exact congrArg OnePoint.some (ring_period z r t)
    · change CurveIsotopic P (m.symm '' range (fun s : ℝ => (ringMap z r s : Y)))
        (range fun t : ℝ => m.symm (ringMap z r t))
      rw [← Set.range_comp]
      exact CurveIsotopic.refl _ _
  obtain ⟨k,_,_,top⟩ := External.simple_cyclic_cover sphere fin hp hC hC.1.some.symm
    (TeichmullerSpace.mk M)
  have hle : H ≤ k := top.2 ⟨M,rfl,rep⟩
  refine ⟨C,hC,?_⟩
  change Real.pi / (2 * cylinderHeight (TeichmullerSpace.mk M) C false) ≤ _
  rw [cylinderHeight,top.csSup_eq]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    (mul_le_mul_of_nonneg_left hle (by norm_num))

/-- Among n+1 disjoint intervals at most n can meet a list of n numbers. -/
private theorem gap_of_card {α : Type} [Fintype α] (f : α → ℝ)
    (R : ℕ → ℝ) (inc : Monotone R) :
    ∃ i : ℕ, i ≤ Fintype.card α ∧ ∀ a, ¬ (R i < f a ∧ f a < R (i+1)) := by
  by_contra! fail
  have pick (i : Fin (Fintype.card α + 1)) :
      ∃ a, R i.val < f a ∧ f a < R (i.val + 1) := by
    obtain ⟨a,h,k⟩ := fail i.val (by omega)
    exact ⟨a,h,k⟩
  choose p lo hi using pick
  have mono : StrictMono (f ∘ p) := by
    intro i j h
    exact (hi i).trans_le ((inc (Nat.succ_le_of_lt h)).trans (lo j).le)
  have le := Fintype.card_le_of_injective p (fun a b eq => mono.injective (congrArg f eq))
  rw [Fintype.card_fin] at le
  omega

/-- Uniform control of ratios of affine distances between labels in the
thick part. For the n+1 consecutive candidate annuli one must avoid all
n marks. Its strip height would force a curve shorter than ε. -/
theorem thick_ratio (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) (fin : P.Finite) (hp : 3 ≤ P.ncard)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (m : S ≃ₜ Y) (hm : PositiveMarking m),
      (∀ C, EssentialCurve P C → ε ≤ geodesicLength (TeichmullerSpace.mk (hm.marked P)) C) →
      (∞ : Y) ∈ m '' P → ∀ z w u : ℂ, (z : Y) ∈ m '' P → (w : Y) ∈ m '' P →
        (u : Y) ∈ m '' P → w ≠ z → ‖u-z‖ ≤ R * ‖w-z‖ := by
  let H := Real.pi / ε
  have hH : 0 < H := by unfold H; positivity
  have lt : Real.pi / (2 * H) < ε := by
    rw [div_lt_iff₀ (by positivity), show ε * (2 * H) = 2 * Real.pi by
      unfold H
      field_simp]
    linarith [Real.pi_pos]
  let k := Real.exp (Real.pi * H)
  have hk : 1 < k := Real.one_lt_exp_iff.mpr (by positivity)
  have pk : 0 < k := one_pos.trans hk
  have big : 1 < k ^ 2 := one_lt_pow₀ hk (by decide)
  refine ⟨2 * (k^2)^(P.ncard + 1),by positivity,?_⟩
  intro m hm thick hi z w u hz hw hu ne
  by_contra! huge
  let R (i : ℕ) := (2 * ‖w-z‖) * (k^2)^i
  have hd : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have inc : Monotone R := (show StrictMono R from fun i j h =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ big h) (by positivity)).monotone
  let : Fintype P := fin.fintype
  obtain ⟨i,small,gap⟩ := gap_of_card (fun x : P => ‖south (m x)-z‖) R inc
  rw [fintypeCard_eq_ncard] at small
  let r := R i * k
  have hr : 0 < r := by unfold r R; positivity
  have inner : r * Real.exp (-(Real.pi * H)) = R i := by
    rw [Real.exp_neg]
    change R i * k * k⁻¹ = _
    rw [mul_assoc,mul_inv_cancel₀ pk.ne',mul_one]
  have outer : r * Real.exp (Real.pi * H) = R (i+1) := by
    change R i * k * k = _
    unfold R
    rw [pow_succ]
    ring
  have near : ‖w-z‖ < r * Real.exp (-(Real.pi * H)) := by
    rw [inner]
    refine lt_of_lt_of_le ?_ (inc (Nat.zero_le i))
    simp only [R,pow_zero,mul_one]
    linarith
  have far : r * Real.exp (Real.pi * H) < ‖u-z‖ := by
    rw [outer]
    refine lt_of_le_of_lt (inc (Nat.succ_le_succ small)) ?_
    unfold R
    convert huge using 1
    rw [Nat.succ_eq_add_one]
    ring
  obtain ⟨C,hC,short⟩ := short_of_ring sphere fin hp m hm z w u hz hw hu hi ne r H hr hH
    near far (by
      rintro a ⟨x,hx,e⟩
      rw [inner,outer]
      simpa only [e,south_coe] using gap ⟨x,hx⟩)
  exact lt.not_ge ((thick C hC).trans short)

end Surface
end
