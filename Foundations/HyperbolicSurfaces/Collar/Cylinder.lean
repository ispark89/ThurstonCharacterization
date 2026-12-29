/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.HyperbolicPlane
public import Foundations.RiemannSurfaces.ComplexInverse

@[expose] public section
/-! # Holomorphic coordinates on cyclic covers and collars -/
open Set
open scoped Manifold ContDiff
noncomputable section
namespace Surface

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

open Collar

variable {C : Cover X} {D : Cover Y}

namespace Collar

open Topology
open scoped unitInterval

/-- The strip of height m, with horizontal period one. The quotient has
modulus m. All holomorphicity assertions restrict to the open strip. -/
def Strip (m : ℝ) := {z : ℂ | |z.im| < m / 2}

theorem Strip.real {m : ℝ} (hm : 0 < m) (x : ℝ) : (x : ℂ) ∈ Strip m := by
  simpa [Strip] using half_pos hm

theorem Strip.add_int {m : ℝ} {z : ℂ} (hz : z ∈ Strip m) (k : ℤ) :
    z + k ∈ Strip m := by
  simpa [Strip] using hz

theorem Strip.convex (m : ℝ) : Convex ℝ (Strip m) := by
  have e : Strip m = {z : ℂ | -(m / 2) < z.im} ∩ {z : ℂ | z.im < m / 2} := by
    ext z
    exact abs_lt (a := z.im) (b := m / 2)
  rw [e]
  exact (convex_halfSpace_gt Complex.imLm.isLinear _).inter
    (convex_halfSpace_lt Complex.imLm.isLinear _)

theorem Strip.isOpen (m : ℝ) : IsOpen (Strip m) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

/-- A hyperbolic surface is path connected. Thus any nonempty strip
cover of it maps onto the entire surface. -/
theorem strip_surjective (C : Cover X) {H : ℝ} (hH : 0 < H) {p : ℂ → X}
    (cov : IsCoveringMap ((Strip H).domRestrict p)) :
    Function.Surjective ((Strip H).domRestrict p) := by
  have convex : Convex ℝ halfPlane := convex_halfSpace_gt Complex.imLm.isLinear _
  let := convex.contractibleSpace ⟨Complex.I,by simp [halfPlane]⟩
  have onto : Function.Surjective (fun z : halfPlane => C.proj z) := by
    intro y
    obtain ⟨z,hz,e⟩ := C.onto y
    exact ⟨⟨z,hz⟩,e⟩
  let := onto.pathConnectedSpace C.covering.continuous
  intro y
  obtain ⟨a,e⟩ := cov.comp_subtypeVal_pathComponent_surjective
    (⟨_, Strip.real hH 0⟩ : Strip H) y
  exact ⟨a.val,e⟩

/-- The universal covering in a strip coordinate adapted to a unit-speed
closed geodesic. Translation by an integer is a deck transformation.
Inverse branches express local biholomorphicity. -/
structure StripCover (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (H : ℝ) where
  pos : 0 < H
  p : ℂ → X
  covering : IsCoveringMap ((Strip H).domRestrict p)
  period : ∀ z ∈ Strip H, ∀ k : ℤ, p (z + k) = p z
  inverse : ∀ z ∈ Strip H, ∃ b : X → ℂ,
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b (p z) ∧ ∀ᶠ w in 𝓝 z, b (p w) = w

/-- Coordinates on a single annulus in the class of h. -/
def AnnulusChart (h : ClosedGeodesic D) (U : Set Y) (m : ℝ) : Prop :=
  0 < m ∧ ∃ u : ℂ → Y,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) ∧ u '' Strip m = U ∧
    (∀ z ∈ Strip m, u (z + 1) = u z) ∧
    (∀ z ∈ Strip m, ∀ w ∈ Strip m, u z = u w → ∃ n : ℤ, z = w + n) ∧
    ∃ H : ContinuousMap (I × I) Y, (∀ t, H (t, 0) = H (t, 1)) ∧
      (∀ s, H (0, s) = h.path (h.length * (s : ℝ))) ∧
      ∀ s, H (1, s) = u (s : ℝ)

end Collar

section
open Filter Topology Thurston
namespace Collar
variable [IsManifold 𝓘(ℂ) ω X]

theorem analytic_at_chart {S : Set ℂ} (op : IsOpen S) {p : ℂ → X}
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p S) {z : ℂ} (hz : z ∈ S) (x : X)
    (hx : p z ∈ (chartAt ℂ x).source) : AnalyticAt ℂ (chartAt ℂ x ∘ p) z := by
  have near := op.mem_nhds hz
  apply analyticAt_of_eventually_diff
  filter_upwards [near, (hp.mdifferentiableAt near).continuousAt.eventually
    ((chartAt ℂ x).open_source.mem_nhds hx)] with y hy h
  exact ((inCharts (f := p) (p := y) (q := x) (mem_chart_source _ _) h).mp
    (hp.mdifferentiableAt (op.mem_nhds hy))).2

theorem strip_inverse {H : ℝ} {p : ℂ → X}
    (cover : IsCoveringMap ((Strip H).domRestrict p))
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p (Strip H)) (z : ℂ) (hz : z ∈ Strip H) :
    ∃ b : X → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b (p z) ∧ ∀ᶠ w in 𝓝 z, b (p w) = w := by
  let a := chartAt ℂ (p z)
  have ax : p z ∈ a.source := mem_chart_source _ _
  have an := analytic_at_chart (Strip.isOpen H) hp hz (p z) ax
  obtain ⟨V,vo,vz,inj⟩ := cover.isLocalHomeomorph.isLocallyInjective ⟨z,hz⟩
  have openV := (Strip.isOpen H).isOpenMap_subtypeVal _ vo
  have near := (hp.mdifferentiableAt ((Strip.isOpen H).mem_nhds hz)).continuousAt.eventually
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

variable [T2Space X]

/-- Identity principle in local coordinates of the target. -/
theorem extend_agreement {S : Set ℂ} (op : IsOpen S) {p q : ℂ → X}
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p S) (hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q S)
    {z : ℂ} (hz : z ∈ S) (freq : ∃ᶠ w in 𝓝[≠] z, p w = q w) :
    ∀ᶠ w in 𝓝 z, p w = q w := by
  have ca := (hp.mdifferentiableAt (op.mem_nhds hz)).continuousAt
  have cb := (hq.mdifferentiableAt (op.mem_nhds hz)).continuousAt
  have eq : p z = q z := by
    by_contra h
    obtain ⟨U,V,ou,ov,mu,mv,d⟩ := t2_separation h
    obtain ⟨w,he,hu,hv⟩ := (freq.and_eventually
      (((ca.eventually (ou.mem_nhds mu)).and (cb.eventually (ov.mem_nhds mv))).filter_mono
        nhdsWithin_le_nhds)).exists
    exact disjoint_left.mp d hu (he.symm ▸ hv)
  let a := chartAt ℂ (p z)
  have ax : p z ∈ a.source := mem_chart_source _ _
  have ay : q z ∈ a.source := eq ▸ ax
  have A := analytic_at_chart op hp hz (p z) ax
  have B := analytic_at_chart op hq hz (p z) ay
  have ev := (A.frequently_eq_iff_eventually_eq B).mp (freq.mono fun _ h => congrArg a h)
  filter_upwards [ca.eventually (a.open_source.mem_nhds ax),
    cb.eventually (a.open_source.mem_nhds ay),ev] with w u v e using a.injOn u v e

theorem periodic_strip {H : ℝ} (pos : 0 < H) {p : ℂ → X}
    (hp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p (Strip H))
    (real : ∀ t : ℝ, p (t + (1 : ℂ)) = p t) :
    ∀ z ∈ Strip H, ∀ k : ℤ, p (z + k) = p z := by
  let q := fun z : ℂ => p (z+1)
  have op := Strip.isOpen H
  have hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q (Strip H) := by
    intro z hz
    have hz' : z+1 ∈ Strip H := by simpa using Strip.add_int hz 1
    exact ((hp.mdifferentiableAt (op.mem_nhds hz')).comp z
      (mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.add_const _))).mdifferentiableWithinAt
  let U := {z | ∀ᶠ w in 𝓝 z, q w = p w}
  have ha : (0 : ℂ) ∈ Strip H := by simpa using Strip.real pos 0
  have hh : (0 : ℂ) ∈ U := by
    apply extend_agreement op hq hp ha
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun e => hx (Complex.ofReal_eq_zero.mp e)
    exact ht.frequently (Eventually.of_forall real).frequently
  have all : Strip H ⊆ U := by
    apply (Strip.convex H).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨0,ha,hh⟩
    rintro z ⟨hz,hs⟩
    by_cases h : z ∈ U
    · exact h
    apply extend_agreement op hq hp hs
    apply (mem_closure_ne_iff_frequently_within (s := {w | q w = p w})).mp
    apply closure_mono (s := U) _ hz
    intro w hw
    exact ⟨(show ∀ᶠ v in 𝓝 w, q v = p v from hw).self_of_nhds, fun e => h ((show w = z from e) ▸ hw)⟩
  have step (z) (hz : z ∈ Strip H) : p (z+1) = p z := (show ∀ᶠ w in 𝓝 z, q w = p w from all hz).self_of_nhds
  intro z hz k
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,step _ (Strip.add_int hz _),ih]
  | pred i ih =>
    have h := step _ (Strip.add_int hz (-↑i-1))
    rw [Int.cast_sub,Int.cast_one,add_assoc,sub_add_cancel] at h
    rw [Int.cast_sub,Int.cast_one]
    exact h.symm.trans ih

end Collar
end


section
variable [hX : T2Space X] [hY : T2Space Y]
  [mX : IsManifold 𝓘(ℂ) ω X] [mY : IsManifold 𝓘(ℂ) ω Y]

namespace Collar
namespace Polar
open scoped ComplexConjugate
open Complex

def cay (a z : ℂ) := (z-a)/(z-conj a)
def quad (z w : ℂ) := normSq (z-w) / (4 * z.im * w.im)

theorem quad_dist {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    quad z w = Real.sinh (planeDist z w)^2 := by
  unfold quad planeDist
  rw [Real.sinh_arsinh, div_pow, mul_pow, Complex.sq_norm, Real.sq_sqrt (by positivity)]
  ring

theorem quad_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    0 ≤ quad z w := div_nonneg (normSq_nonneg _) (by positivity)

theorem away_conj {a z : ℂ} (ha : 0 < a.im) (hz : 0 < z.im) : z - conj a ≠ 0 := by
  have h : 0 < (z-conj a).im := by simp; linarith
  intro e
  simp [e] at h

theorem norm_conj_shift {z a : ℂ} (hz : 0 < z.im) (ha : 0 < a.im) :
    normSq (z-conj a) = 4 * z.im * a.im * (quad z a + 1) := by
  unfold quad
  field_simp
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

theorem cay_diff {a z w : ℂ} (ha : 0 < a.im) (hz : 0 < z.im) (hw : 0 < w.im) :
    normSq (cay a z - cay a w) =
      quad z w / ((quad z a + 1) * (quad w a + 1)) := by
  have h : cay a z - cay a w =
      (z-w)*(a-conj a)/((z-conj a)*(w-conj a)) := by
    unfold cay
    have := away_conj ha hz
    have := away_conj ha hw
    field_simp
    ring
  have e : normSq (a-conj a) = 4*a.im^2 := by
    simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
    ring
  rw [h,normSq_div,map_mul,map_mul,e,norm_conj_shift hz ha,norm_conj_shift hw ha]
  conv_rhs => lhs; unfold quad
  have hz' := quad_pos hz ha
  have hw' := quad_pos hw ha
  field_simp

theorem comp_cay {f : ℂ → ℂ} (iso : PlaneIsometry f) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    normSq (cay (f I) (f z) - cay (f I) (f w)) = normSq (cay I z - cay I w) := by
  have hi : 0 < I.im := by simp
  have comp (a b : ℂ) (ha : 0 < a.im) (hb : 0 < b.im) : quad (f a) (f b) = quad a b := by
    rw [quad_dist (iso.1.1 ha) (iso.1.1 hb), iso.2 a ha b hb, quad_dist ha hb]
  rw [cay_diff (iso.1.1 hi) (iso.1.1 hz) (iso.1.1 hw), cay_diff hi hz hw,
    comp z w hz hw, comp z I hz hi, comp w I hw hi]

theorem norm_cay {f : ℂ → ℂ} (iso : PlaneIsometry f) {z : ℂ} (hz : 0 < z.im) :
    normSq (cay (f I) (f z)) = normSq (cay I z) := by
  have c (a : ℂ) : cay a a = 0 := by simp [cay]
  simpa only [c, sub_zero] using comp_cay iso hz (show 0 < I.im by simp)

theorem twoI : cay I (2*I) = 1/3 := by
  unfold cay
  rw [conj_I]
  have h : 2 * I - -I ≠ 0 := by
    rw [← conj_I]
    exact away_conj (by simp) (by norm_num)
  field_simp
  ring

theorem plusI : cay I (1+I) = (1-2*I)/5 := by
  unfold cay
  rw [conj_I]
  have h : 1+I - -I ≠ 0 := by
    rw [← conj_I]
    exact away_conj (by simp) (by norm_num)
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Disk coordinates based at I determine a Euclidean rotation or reflection.
Distance to two non-collinear landmarks resolves the sign globally. -/
theorem cay_rigid {f : ℂ → ℂ} (iso : PlaneIsometry f) :
    ∃ r : ℂ, (∀ z ∈ halfPlane, cay (f I) (f z) = r * cay I z) ∨
      (∀ z ∈ halfPlane, cay (f I) (f z) = r * conj (cay I z)) := by
  let r := cay (f I) (f (2*I)) * 3
  have h2 : 0 < (2*I).im := by norm_num
  have h1 : 0 < (1+I).im := by norm_num
  have nr : normSq r = 1 := by
    unfold r
    rw [map_mul,norm_cay iso h2,twoI]
    norm_num
  have rn : r ≠ 0 := by intro he; simp [he] at nr
  let v := fun z => cay (f I) (f z) / r
  have nv (z : ℂ) (hz : 0 < z.im) : normSq (v z) = normSq (cay I z) := by
    unfold v
    rw [normSq_div, nr, div_one, norm_cay iso hz]
  have dot (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
      (v z).re * (v w).re + (v z).im * (v w).im =
      (cay I z).re * (cay I w).re + (cay I z).im * (cay I w).im := by
    have h : normSq (v z - v w) = normSq (cay I z - cay I w) := by
      unfold v
      rw [← sub_div,normSq_div,nr, div_one,comp_cay iso hz hw]
    rw [normSq_sub, normSq_sub, nv z hz, nv w hw] at h
    simp only [mul_re, conj_re, conj_im] at h
    linarith
  have b : v (2*I) = 1/3 := by
    unfold v
    rw [div_eq_iff rn]
    unfold r
    ring
  have re (z : ℂ) (hz : 0 < z.im) : (v z).re = (cay I z).re := by
    have h := dot z _ hz h2
    rw [b, twoI] at h
    norm_num at h
    linarith
  have eq := nv _ h1
  rw [normSq_apply, normSq_apply, re _ h1] at eq
  have sq : (v (1+I)).im ^ 2 = (cay I (1+I)).im ^ 2 := by linarith
  have ni : (cay I (1+I)).im ≠ 0 := by rw [plusI]; norm_num
  refine ⟨r,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with sign|sign
  · left
    intro z hz
    rw [mul_comm, ← div_eq_iff rn]
    change v z = cay I z
    apply Complex.ext (re z hz)
    have h := dot z _ hz h1
    rw [re z hz,re _ h1,sign] at h
    exact mul_right_cancel₀ ni (add_left_cancel h)
  · right
    intro z hz
    rw [mul_comm, ← div_eq_iff rn]
    change v z = conj (cay I z)
    refine Complex.ext (by rw [conj_re]; exact re z hz) ?_
    have h := dot z _ hz h1
    rw [re z hz,re _ h1,sign] at h
    rw [conj_im]
    apply mul_right_cancel₀ ni
    linarith

def reflect (z : ℂ) := -conj z

theorem reflect_upper {z : ℂ} (hz : z ∈ halfPlane) : reflect z ∈ halfPlane := by
  simpa [halfPlane, reflect] using hz

theorem reflect_cay (z : ℂ) : cay I (reflect z) = conj (cay I z) := by
  simp only [cay, reflect, conj_I, map_div₀, map_sub, map_neg]
  rw [show -conj z - I = -(conj z - -I) by ring,
    show -conj z - -I = -(conj z - - -I) by ring, neg_div_neg_eq]

theorem cay_reg {f : ℂ → ℂ} {a : ℂ} (ha : 0 < a.im) (hf : MapsTo f halfPlane halfPlane)
    (r : ℂ) (eq : ∀ z ∈ halfPlane, cay a (f z) = r * cay I z) :
    DifferentiableOn ℂ f halfPlane := by
  let C := fun z => r * cay I z
  have h (z : ℂ) (hz : z ∈ halfPlane) : f z - a = C z * (f z - conj a) := by
    exact (div_eq_iff (away_conj ha (hf hz))).mp (eq z hz)
  have neq (z : ℂ) (hz : z ∈ halfPlane) : 1 - C z ≠ 0 := by
    intro he
    have e := h z hz
    rw [← sub_eq_zero.mp he,one_mul] at e
    have e' := congrArg Complex.im (sub_right_inj.mp e)
    rw [conj_im] at e'
    linarith
  have hz : ∀ z ∈ halfPlane, z - conj I ≠ 0 :=
    fun _ hz => away_conj (by simp) hz
  have d : DifferentiableOn ℂ C halfPlane := by
    unfold C cay
    fun_prop (disch := assumption)
  have e : DifferentiableOn ℂ (fun z => (a-C z * conj a)/(1-C z)) halfPlane := by
    fun_prop (disch := assumption)
  apply e.congr
  intro z hz
  rw [eq_div_iff (neq z hz)]
  linear_combination h z hz

theorem plane_direct {f : ℂ → ℂ} (iso : PlaneIsometry f) :
    DifferentiableOn ℂ f halfPlane ∨ DifferentiableOn ℂ (f ∘ reflect) halfPlane := by
  obtain ⟨r, h|h⟩ := cay_rigid iso
  · exact .inl (cay_reg (iso.1.1 (show I ∈ halfPlane by simp [halfPlane])) iso.1.1 r h)
  · right
    apply cay_reg (iso.1.1 (show I ∈ halfPlane by simp [halfPlane]))
      (fun _ hz => iso.1.1 (reflect_upper hz)) r
    intro z hz
    rw [h _ (reflect_upper hz), reflect_cay, starRingEnd_self_apply]

theorem axis_cosh {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    Real.cosh (2*planeDist z (axis t)) * (2*z.im*Real.exp (2*t)) =
      ‖z‖^2 + Real.exp (2*t)^2 := by
  have ha : 0 < (axis t).im := by simp only [axis, mul_im, I_re, I_im, ofReal_im, ofReal_re, mul_zero, one_mul, zero_add]; exact Real.exp_pos _
  rw [Real.cosh_two_mul, Real.cosh_sq, ← quad_dist hz ha, Complex.sq_norm]
  unfold quad
  simp only [axis, mul_im, I_re, I_im, ofReal_im, ofReal_re,
    mul_zero, one_mul, zero_add]
  field_simp
  simp only [normSq_apply, sub_im, sub_re, mul_im, mul_re, I_re, I_im, ofReal_im, ofReal_re]
  ring

/-- The hyperbolic band is a sector in the upper half-plane. -/
theorem band_cos {z : ℂ} {l : ℝ} (hl : 0 < l) :
    z ∈ band l ↔ ‖z‖ < z.im * Real.cosh (2 * eta l) := by
  have he := (eta_formulas hl).1
  have comp (t) : planeDist z (axis t) < eta l ↔
      Real.cosh (2*planeDist z (axis t)) < Real.cosh (2*eta l) := by
    have x : 0 ≤ planeDist z (axis t) := Real.arsinh_nonneg_iff.mpr (by positivity)
    rw [Real.cosh_strictMonoOn.lt_iff_lt
      (show 2*planeDist z (axis t) ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith)
      (show 2*eta l ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hz,t,ht⟩
    change 0 < z.im at hz
    apply lt_of_mul_lt_mul_right _ (Real.exp_pos (2*t)).le
    have h := mul_lt_mul_of_pos_right ((comp t).mp ht)
      (show 0 < 2*z.im*Real.exp (2*t) by positivity)
    rw [axis_cosh hz] at h
    nlinarith only [h, sq_nonneg (‖z‖ - Real.exp (2*t))]
  · intro h
    have hz : 0 < z.im := pos_of_mul_pos_left (lt_of_le_of_lt (norm_nonneg _) h)
      (Real.cosh_pos _).le
    have hn := hz.trans_le (Complex.im_le_norm _)
    let t := Real.log ‖z‖ / 2
    have eq : Real.exp (2*t) = ‖z‖ := by unfold t; rw [mul_div_cancel₀ _ two_ne_zero,Real.exp_log hn]
    refine ⟨hz,t,(comp _).mpr ?_⟩
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*z.im*Real.exp (2*t) by positivity)
    rw [axis_cosh hz,eq]
    nlinarith only [mul_lt_mul_of_pos_right h hn]

def angle (l : ℝ) := Real.pi - 2 * Real.arctan (Real.exp l)

theorem angle_bounds {l : ℝ} (hl : 0 < l) : 0 < angle l ∧ angle l < Real.pi/2 := by
  unfold angle
  have h : Real.arctan 1 < Real.arctan (Real.exp l) :=
    Real.arctan_lt_arctan_iff.mpr (by simpa using Real.exp_lt_exp.mpr hl)
  rw [Real.arctan_one] at h
  constructor <;> linarith [Real.arctan_lt_pi_div_two (Real.exp l)]

theorem angle_cos {l : ℝ} (hl : 0 < l) :
    Real.cos (angle l) * Real.cosh (2*eta l) = 1 := by
  have aux : Real.cos (angle l) * Real.cosh l = Real.sinh l := by
    unfold angle
    rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_arctan,
      div_pow, Real.sq_sqrt (by positivity), Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp
    ring
  apply mul_right_cancel₀ (Real.sinh_pos_iff.mpr hl).ne'
  rw [mul_assoc, (eta_formulas hl).2.2, aux, one_mul]

theorem strip_scaled {l x : ℝ} (hl : 0 < l) :
    |x| < collarModulus l / 2 ↔ |2*l*x| < angle l := by
  have e : 2 * l * (collarModulus l / 2) = angle l := by
    unfold collarModulus depth angle
    field_simp
    ring
  rw [abs_mul,abs_of_pos (show 0 < 2*l by positivity),← e,mul_lt_mul_iff_right₀ (by positivity)]

theorem strip_pos {l : ℝ} (hl : 0 < l) : 0 < collarModulus l := by
  have h := (strip_scaled (x:=0) hl).mpr (by simpa using (angle_bounds hl).1)
  rw [abs_zero] at h
  linarith

theorem band_arg {z : ℂ} {l : ℝ} (hl : 0 < l) (hz : z ≠ 0) :
    z ∈ band l ↔ |(-I*z).arg| < angle l := by
  have hp : -I*z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz
  have h : Real.cos (-I*z).arg = z.im / ‖z‖ := by
    rw [Complex.cos_arg hp]
    simp [mul_re]
  have a : |(-I*z).arg| ∈ Icc 0 Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩⟩
  have b : angle l ∈ Icc 0 Real.pi :=
    ⟨(angle_bounds hl).1.le, by linarith [(angle_bounds hl).2,Real.pi_pos]⟩
  rw [band_cos hl, ← Real.strictAntiOn_cos.lt_iff_gt b a, Real.cos_abs, h,
      lt_div_iff₀ (norm_pos_iff.mpr hz)]
  conv_rhs => rw [← mul_lt_mul_iff_left₀ (Real.cosh_pos (2*eta l))]
  rw [mul_right_comm (Real.cos _), angle_cos hl, one_mul]

def chart (l : ℝ) (z : ℂ) := I * Complex.exp ((↑(2*l) : ℂ)*z)

theorem chart_ne (l : ℝ) (z : ℂ) : chart l z ≠ 0 :=
  mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)

theorem undo (l : ℝ) (z : ℂ) : -I * chart l z = Complex.exp ((↑(2*l) : ℂ)*z) := by
  unfold chart
  rw [←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

theorem chart_arg {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ Strip (collarModulus l)) :
    (-I * chart l z).arg = 2*l*z.im := by
  have h := (strip_scaled hl).mp hz
  have ha := (angle_bounds hl).2
  have h₁ : ((↑(2*l) : ℂ)*z).im = 2*l*z.im := by simp [mul_im]
  rw [undo,←Complex.log_im,Complex.log_exp,h₁]
  · rw [h₁]
    linarith [(abs_lt.mp h).1,Real.pi_pos]
  · rw [h₁]
    linarith [(abs_lt.mp h).2,Real.pi_pos]

theorem chart_re {l : ℝ} (z : ℂ) : logRadius (chart l z) = l*z.re := by
  unfold chart logRadius
  rw [norm_mul,norm_I,one_mul,norm_exp,Real.log_exp]
  simp only [mul_re,ofReal_im,ofReal_re]
  ring

/-- Exponentiating a strip of the specified height gives the whole band. -/
theorem chart_image {l : ℝ} (hl : 0 < l) :
    chart l '' Strip (collarModulus l) = band l := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [band_arg hl (chart_ne l _),chart_arg hl hw]
    exact (strip_scaled hl).mp hw
  · intro hz
    have nz : z ≠ 0 := by
      have h : 0 < z.im := hz.1
      intro e
      rw [e,zero_im] at h
      exact lt_irrefl 0 h
    have e : (↑(2*l) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    refine ⟨Complex.log (-I*z) / ↑(2*l), ?_, ?_⟩
    · apply (strip_scaled hl).mpr
      have eq := congrArg Complex.im (mul_div_cancel₀ (Complex.log (-I*z)) e)
      rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,log_im] at eq
      rw [eq]
      exact (band_arg hl nz).mp hz
    · unfold chart
      rw [mul_div_cancel₀ _ e, Complex.exp_log (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) nz),
        ← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]

theorem chart_inj {l : ℝ} (hl : 0 < l) {z w : ℂ} (hz : z ∈ Strip (collarModulus l))
    (hw : w ∈ Strip (collarModulus l))
    (eq : cylinder l (chart l z) = cylinder l (chart l w)) : ∃ n : ℤ, z = w + n := by
  obtain ⟨n,h⟩ := (cylinder_second hl _ _).mp (congrArg Prod.snd eq)
  rw [chart_re,chart_re] at h
  have e : chart l z / (‖chart l z‖ : ℂ) = chart l w / (‖chart l w‖ : ℂ) :=
    congrArg Prod.fst eq
  have arg (a : ℂ) : ((-I)*(chart l a / (‖chart l a‖ : ℂ))).arg =
      (-I * chart l a).arg := by
    rw [← mul_div_assoc, div_eq_mul_inv, mul_comm, ← ofReal_inv,
      Complex.arg_ofReal_mul (inv_pos.mpr (norm_pos_iff.mpr (chart_ne l a))) _]
  have h' := congrArg (fun v => (-I*v).arg) e
  change (-I * (chart l z / _)).arg = (-I * (chart l w / _)).arg at h'
  rw [arg,arg,chart_arg hl hz,chart_arg hl hw] at h'
  refine ⟨n, Complex.ext ?_ ?_⟩
  · rw [add_re,intCast_re]
    apply mul_left_cancel₀ hl.ne'
    linarith
  · rw [add_im,intCast_im,add_zero]
    exact mul_left_cancel₀ (by positivity : 2*l ≠ 0) h'

theorem chart_period {l : ℝ} (hl : 0 < l) (z : ℂ) :
    cylinder l (chart l (z+1)) = cylinder l (chart l z) := by
  apply Prod.ext
  · have e : chart l (z+1) = (Real.exp (2*l) : ℂ) * chart l z := by
      unfold chart
      rw [mul_add,mul_one,Complex.exp_add,ofReal_exp]
      ring
    unfold cylinder
    simp only [e, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      ofReal_mul]
    rw [mul_div_mul_left _ _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  · rw [cylinder_second hl,chart_re,chart_re]
    exact ⟨1,by simp [add_re]; ring⟩

theorem chart_axis (l t : ℝ) : chart l t = axis (l*t) := by
  unfold chart axis
  rw [ofReal_exp,← ofReal_mul, mul_assoc]

theorem reflect_twice (z : ℂ) : reflect (reflect z) = z := by simp [reflect]

theorem reflect_band {l : ℝ} (hl : 0 < l) : reflect '' band l = band l := by
  have h (z : ℂ) (hz : z ∈ band l) : reflect z ∈ band l := by
    simpa only [band_cos hl,reflect,norm_neg,norm_conj,neg_im,conj_im,neg_neg] using hz
  exact Subset.antisymm (image_subset_iff.mpr (fun _ hz => h _ hz))
    (fun z hz => ⟨reflect z,h z hz,reflect_twice z⟩)

theorem reflect_axis (t : ℝ) : reflect (axis t) = axis t := by
  simp only [reflect,axis,map_mul,conj_I,conj_ofReal,neg_mul,neg_neg]

theorem cylinder_reflect (l : ℝ) (z w : ℂ) :
    cylinder l (reflect z) = cylinder l (reflect w) ↔ cylinder l z = cylinder l w := by
  have e (u : ℂ) : cylinder l (reflect u) = (reflect (cylinder l u).1,(cylinder l u).2) := by
    simp only [reflect,cylinder,norm_neg,norm_conj,map_div₀,conj_ofReal,neg_div]
  rw [e,e,Prod.mk.injEq,Prod.ext_iff]
  exact and_congr_left' (Function.LeftInverse.injective reflect_twice).eq_iff

omit hY mY in
/-- Precompose with reflection when necessary to obtain a holomorphic
coordinate without moving any point of the axis. -/
theorem model_positive (h : ClosedGeodesic D) (U : Set Y) (hc : IsModelCollar h U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f halfPlane ∧ MapsTo f halfPlane halfPlane ∧
    (∀ t : ℝ, D.proj (f (axis t)) = h.path t) ∧
    U = (D.proj ∘ f) '' band h.length ∧
    ∀ z ∈ band h.length, ∀ w ∈ band h.length,
      (D.proj (f z) = D.proj (f w) ↔ cylinder h.length z = cylinder h.length w) := by
  obtain ⟨_, f, iso, core, im, eq⟩ := hc
  rcases plane_direct iso with d|d
  · exact ⟨f,d,iso.1.1,core,im,eq⟩
  · refine ⟨f ∘ reflect,d,(fun _ hz => iso.1.1 (reflect_upper hz)),?_,?_,?_⟩
    · intro t
      rw [Function.comp_apply,reflect_axis,core]
    · rw [image_comp, image_comp, reflect_band h.pos, ← image_comp]
      exact im
    · have mem (z : ℂ) (hz : z ∈ band h.length) : reflect z ∈ band h.length :=
        (reflect_band h.pos).le (mem_image_of_mem _ hz)
      intro z hz w hw
      exact (eq _ (mem z hz) _ (mem w hw)).trans (cylinder_reflect _ z w)

theorem chart_hol (l : ℝ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (chart l) := by
  have d : Differentiable ℂ (chart l) := by
    unfold chart
    fun_prop
  exact d.mdifferentiable

omit hY mY in
theorem model_chart (h : ClosedGeodesic D) (U : Set Y) (hc : IsModelCollar h U) :
    AnnulusChart h U (collarModulus h.length) := by
  obtain ⟨f,df,F,eq,im,inj⟩ := model_positive h U hc
  have hp := strip_pos h.pos
  have mem : MapsTo (chart h.length) (Strip (collarModulus h.length)) (band h.length) :=
    image_subset_iff.mp (chart_image h.pos).le
  have core (x : ℝ) : D.proj (f (chart h.length x)) = h.path (h.length * x) := by
    rw [chart_axis,eq]
  refine ⟨hp, D.proj ∘ f ∘ chart h.length, ?_,?_,?_,?_,?_⟩
  · exact (D.holomorphic.comp df.mdifferentiableOn F).comp
      (chart_hol _).mdifferentiableOn (fun _ hz => (mem hz).1)
  · rw [image_comp, image_comp, chart_image h.pos,← image_comp,im]
  · intro z hz
    have hz' : z+1 ∈ Strip (collarModulus h.length) := by simpa using Strip.add_int hz 1
    exact (inj _ (mem hz') _ (mem hz)).mpr (chart_period h.pos z)
  · intro z hz w hw e
    exact chart_inj h.pos hz hw ((inj _ (mem hz) _ (mem hw)).mp e)
  · have cont : Continuous h.path := D.covering.continuous.comp
      (h.liftLine.continuous.subtype_mk h.liftLine.upper)
    refine ⟨⟨fun z => h.path (h.length * (z.2 : ℝ)),
      cont.comp (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))⟩, ?_, ?_, ?_⟩
    · intro t
      change h.path (h.length * (0 : ℝ)) = h.path (h.length * (1 : ℝ))
      rw [mul_zero,mul_one]
      exact h.periodic.eq.symm
    · exact fun _ => rfl
    · exact fun s => (core s).symm

theorem axis_im (t : ℝ) : (axis t).im = Real.exp (2*t) := by
  simp only [axis, mul_im, I_re,I_im, ofReal_re, ofReal_im,mul_zero,one_mul,zero_add]

theorem axis_upper (t : ℝ) : 0 < (axis t).im := by rw [axis_im]; positivity

theorem axis_quad (s t : ℝ) : quad (axis s) (axis t) = Real.sinh (s-t)^2 := by
  have e (u : ℝ) : Real.exp (2*u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add,sq]
  have r (u : ℝ) : (axis u).re = 0 := by
    simp only [axis,mul_re,I_re,I_im,zero_mul,ofReal_im,mul_zero,sub_zero]
  unfold quad
  rw [normSq_apply,sub_re,sub_im,r,r,axis_im,axis_im,e,e,Real.sinh_eq, Real.exp_neg,Real.exp_sub]
  field_simp
  ring

theorem axis_cay (t : ℝ) : cay I (axis t) =
    ((Real.exp (2*t) - 1)/(Real.exp (2*t)+1) : ℝ) := by
  unfold cay axis
  rw [conj_I, sub_neg_eq_add, ofReal_div, ofReal_sub, ofReal_add, ofReal_one]
  rw [show I * (Real.exp (2*t) : ℂ) - I = I*((Real.exp (2*t) : ℂ)-1) by ring,
    show I * (Real.exp (2*t) : ℂ) + I = I*((Real.exp (2*t) : ℂ)+1) by ring,
    mul_div_mul_left _ _ I_ne_zero]

theorem line_cay (g : GeodesicLine) :
    ∃ r : ℂ, normSq r = 1 ∧ ∀ t, cay (g.point 0) (g.point t) = r * cay I (axis t) := by
  let d := fun t => (Real.exp (2*t) - 1)/(Real.exp (2*t)+1)
  let a := fun t => cay (g.point 0) (g.point t)
  have d1 : 0 < d 1 := div_pos (sub_pos.mpr (by norm_num)) (by positivity)
  have comp (s t : ℝ) : quad (g.point s) (g.point t) = quad (axis s) (axis t) := by
    rw [quad_dist (g.upper s) (g.upper t),g.unitSpeed,axis_quad]
    rcases le_total 0 (s-t) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Real.sinh_neg,neg_sq]
  have zero : axis 0 = I := by simp [axis]
  have eq (s t : ℝ) : normSq (a s - a t) = normSq ((d s : ℂ) - (d t : ℂ)) := by
    unfold a d
    rw [← axis_cay, ← axis_cay, cay_diff (g.upper _) (g.upper _) (g.upper _),
      cay_diff (show 0 < I.im by simp) (axis_upper _) (axis_upper _),comp,comp,comp,zero]
  have norm (t) : normSq (a t) = d t ^ 2 := by
    have h := eq t 0
    have z : a 0 = 0 := by simp [a,cay]
    have z' : d 0 = 0 := by simp [d]
    simpa only [z,z',ofReal_zero,sub_zero,normSq_ofReal,sq] using h
  let r := a 1 / (d 1 : ℂ)
  have nr : normSq r = 1 := by
    unfold r
    rw [normSq_div,norm,normSq_ofReal,sq,div_self (by positivity)]
  refine ⟨r,nr,fun t => ?_⟩
  rw [axis_cay]
  change a t = r * (d t : ℂ)
  have dot := eq t 1
  rw [normSq_sub,normSq_sub,norm,norm] at dot
  have pair : (a t * conj (a 1)).re = d t * d 1 := by
    simp only [conj_ofReal,normSq_ofReal,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at dot
    rw [mul_re]
    linarith
  change a t = (a 1 / (d 1 : ℂ)) * (d t : ℂ)
  rw [div_mul_eq_mul_div,eq_div_iff (ofReal_ne_zero.mpr d1.ne'),← sub_eq_zero,
    ← normSq_eq_zero, normSq_sub,map_mul,map_mul,norm,norm,normSq_ofReal,normSq_ofReal]
  rw [map_mul,conj_ofReal,show a t * (d 1 : ℂ) * (conj (a 1) * (d t : ℂ)) =
    (a t * conj (a 1)) * ((d 1*d t : ℝ) : ℂ) by push_cast; ring]
  rw [mul_re,pair,ofReal_re,ofReal_im]
  ring

def uncay (a w : ℂ) := (a - w * conj a) / (1-w)

theorem cay_disk {a z : ℂ} (ha : 0 < a.im) (hz : 0 < z.im) : normSq (cay a z) < 1 := by
  rw [cay,normSq_div,div_lt_one (normSq_pos.mpr (away_conj ha hz))]
  simp only [normSq_apply,sub_re,sub_im,conj_im,conj_re]
  nlinarith [mul_pos ha hz]

theorem disk_denom {w : ℂ} (hw : normSq w < 1) : 1 - w ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he,map_one] at hw
  exact lt_irrefl _ hw

theorem uncay_upper {a w : ℂ} (ha : 0 < a.im) (hw : normSq w < 1) :
    0 < (uncay a w).im := by
  rw [uncay,div_im,← sub_div]
  apply div_pos _ (normSq_pos.mpr (disk_denom hw))
  have h := mul_pos ha (sub_pos.mpr hw)
  simp only [normSq_apply,sub_re,sub_im,mul_re,mul_im,conj_im,conj_re,one_im,one_re] at h ⊢
  linarith

theorem cay_uncay {a w : ℂ} (ha : 0 < a.im) (hw : normSq w < 1) :
    cay a (uncay a w) = w := by
  rw [cay,div_eq_iff (away_conj ha (uncay_upper ha hw))]
  have hn := disk_denom hw
  unfold uncay
  field_simp
  ring

theorem uncay_cay {a z : ℂ} (ha : 0 < a.im) (hz : 0 < z.im) :
    uncay a (cay a z) = z := by
  rw [uncay,div_eq_iff (disk_denom (cay_disk ha hz))]
  have hn := away_conj ha hz
  unfold cay
  field_simp
  ring

def changeBase (a b r : ℂ) (z : ℂ) := uncay b (r * cay a z)

theorem rotate_disk {a r z : ℂ} (ha : 0 < a.im) (hr : normSq r = 1) (hz : 0 < z.im) :
    normSq (r * cay a z) < 1 := by rw [map_mul,hr,one_mul]; exact cay_disk ha hz

theorem changeBase_on {a b r : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hr : normSq r = 1) :
    MapsTo (changeBase a b r) halfPlane halfPlane :=
  fun _ hz => uncay_upper hb (rotate_disk ha hr hz)

theorem changeBase_diff {a b r : ℂ} (ha : 0 < a.im) (hr : normSq r = 1) :
    DifferentiableOn ℂ (changeBase a b r) halfPlane := by
  have h : ∀ z ∈ halfPlane, z - conj a ≠ 0 := fun _ hz => away_conj ha hz
  have d : DifferentiableOn ℂ (fun z => r * cay a z) halfPlane := by
    unfold cay
    fun_prop (disch := assumption)
  have e : ∀ z ∈ halfPlane, 1 - r * cay a z ≠ 0 := fun _ hz =>
    disk_denom (rotate_disk ha hr hz)
  unfold changeBase uncay
  fun_prop (disch := assumption)

theorem changeBase_inv {a b r : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hr : normSq r = 1) :
    LeftInvOn (changeBase b a (conj r)) (changeBase a b r) halfPlane := by
  intro z hz
  unfold changeBase
  rw [cay_uncay hb (rotate_disk ha hr hz),← mul_assoc,mul_comm (conj r),mul_conj,hr,
    ofReal_one,one_mul,uncay_cay ha hz]

def stripHeight (l : ℝ) : ℝ := Real.pi / (2*l)
def unchart (l : ℝ) (z : ℂ) : ℂ := Complex.log (-I*z) / ↑(2*l)

theorem height_iff {l x : ℝ} (hl : 0 < l) :
    |x| < stripHeight l / 2 ↔ |2*l*x| < Real.pi/2 := by
  unfold stripHeight
  rw [abs_mul,abs_of_pos (show 0 < 2*l by positivity)]
  field_simp

theorem chart_full {l : ℝ} (hl : 0 < l) :
    MapsTo (chart l) (Strip (stripHeight l)) halfPlane := by
  intro z hz
  have h := (height_iff hl).mp hz
  change 0 < (chart l z).im
  simp only [chart,mul_im,I_re,I_im,zero_mul,zero_add,one_mul,exp_re,ofReal_re,
    ofReal_im,add_zero]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))

theorem unchart_full {l : ℝ} (hl : 0 < l) :
    MapsTo (unchart l) halfPlane (Strip (stripHeight l)) := by
  intro z hz
  apply (height_iff hl).mpr
  have e : (↑(2*l) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have eq := congrArg Complex.im (mul_div_cancel₀ (Complex.log (-I*z)) e)
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,log_im] at eq
  unfold unchart
  rw [eq,Complex.abs_arg_lt_pi_div_two_iff]
  left
  simpa [mul_re] using (show 0 < z.im from hz)

theorem chart_left {l : ℝ} (hl : 0 < l) :
    LeftInvOn (unchart l) (chart l) (Strip (stripHeight l)) := by
  intro z hz
  have h := (height_iff hl).mp hz
  have h₁ : ((↑(2*l) : ℂ)*z).im = 2*l*z.im := by simp [mul_im]
  have e : (↑(2*l) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [unchart,undo,Complex.log_exp,mul_div_cancel_left₀ _ e]
  · rw [h₁]
    linarith [(abs_lt.mp h).1,Real.pi_pos]
  · rw [h₁]
    linarith [(abs_lt.mp h).2,Real.pi_pos]

theorem chart_right {l : ℝ} (hl : 0 < l) :
    RightInvOn (unchart l) (chart l) halfPlane := by
  intro z hz
  have nz : z ≠ 0 := by
    have h : 0 < z.im := hz
    intro e
    rw [e,zero_im] at h
    exact lt_irrefl 0 h
  have e : (↑(2*l) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [chart,unchart,mul_div_cancel₀ _ e, Complex.exp_log (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) nz),
    ← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]

theorem unchart_cont (l : ℝ) : ContinuousOn (unchart l) halfPlane := by
  intro z hz
  refine ((continuousWithinAt_const.mul continuousWithinAt_id).clog ?_).div_const _
  exact Or.inl (by simpa [mul_re] using (show 0 < z.im from hz))

theorem changeBase_dist {a b r : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hr : normSq r = 1)
    {z w : ℂ} (hz : z ∈ halfPlane) (hw : w ∈ halfPlane) :
    planeDist (changeBase a b r z) (changeBase a b r w) = planeDist z w := by
  let f := changeBase a b r
  have h : MapsTo f halfPlane halfPlane := changeBase_on ha hb hr
  have eq (x : ℂ) (hx : x ∈ halfPlane) : cay b (f x) = r * cay a x :=
    cay_uncay hb (rotate_disk ha hr hx)
  have cn (x y : ℂ) (hx : x ∈ halfPlane) (hy : y ∈ halfPlane) :
      quad (f x) (f y) / ((quad (f x) b+1) * (quad (f y) b+1)) =
      quad x y / ((quad x a+1) * (quad y a+1)) := by
    rw [← cay_diff hb (h hx) (h hy), ← cay_diff ha hx hy,
      eq x hx,eq y hy,← mul_sub,map_mul,hr,one_mul]
  have pa : a ∈ halfPlane := ha
  have fa : f a = b := by simp [f,changeBase,cay,uncay]
  have same (x : ℂ) (hx : x ∈ halfPlane) : quad (f x) b = quad x a := by
    have hs := cn x a hx pa
    have zero (y : ℂ) : quad y y = 0 := by simp [quad]
    rw [fa,zero,zero,zero_add,mul_one,mul_one,div_eq_div_iff
      (by have := quad_pos (h hx) hb; positivity) (by have := quad_pos hx ha; positivity)] at hs
    linarith
  have hs := cn z w hz hw
  rw [same z hz,same w hw] at hs
  have hn : (quad z a + 1)*(quad w a + 1) ≠ 0 :=
    mul_ne_zero (by have := quad_pos hz ha; positivity) (by have := quad_pos hw ha; positivity)
  have hq := (div_left_inj₀ hn).mp hs
  rw [quad_dist (h hz) (h hw),quad_dist hz hw] at hq
  have pos (x y : ℂ) : 0 ≤ Real.sinh (planeDist x y) := by
    rw [planeDist,Real.sinh_arsinh]
    positivity
  apply Real.sinh_strictMono.injective
  exact (sq_eq_sq₀ (pos _ _) (pos _ _)).mp hq

theorem line_normalized (g : GeodesicLine) :
    ∃ f k : ℂ → ℂ, DifferentiableOn ℂ f halfPlane ∧ DifferentiableOn ℂ k halfPlane ∧
      MapsTo f halfPlane halfPlane ∧ MapsTo k halfPlane halfPlane ∧
      LeftInvOn k f halfPlane ∧ RightInvOn k f halfPlane ∧
      (∀ t : ℝ, f (axis t) = g.point t) ∧
      ∀ z ∈ halfPlane, ∀ w ∈ halfPlane, planeDist (k z) (k w) = planeDist z w := by
  obtain ⟨r,hr,eq⟩ := line_cay g
  have hi : 0 < I.im := by simp
  have hg : 0 < (g.point 0).im := g.upper 0
  have hs : normSq (conj r) = 1 := by rw [normSq_conj,hr]
  refine ⟨changeBase I (g.point 0) r,changeBase (g.point 0) I (conj r),
    changeBase_diff hi hr,changeBase_diff hg hs,changeBase_on hi hg hr,changeBase_on hg hi hs,
    changeBase_inv hi hg hr,?_,?_,fun _ hz _ hw => changeBase_dist hg hi hs hz hw⟩
  · have inv := changeBase_inv hg hi hs
    rw [starRingEnd_self_apply] at inv
    exact inv
  · intro t
    rw [changeBase,← eq,uncay_cay hg (g.upper t)]

theorem axis_projection {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (C : Cover X)
    {l : ℝ} (hl : 0 < l) {f k : ℂ → ℂ} (df : DifferentiableOn ℂ f halfPlane)
    (dk : DifferentiableOn ℂ k halfPlane) (hf : MapsTo f halfPlane halfPlane)
    (hk : MapsTo k halfPlane halfPlane) (L : LeftInvOn k f halfPlane)
    (R : RightInvOn k f halfPlane) :
    IsCoveringMap ((Strip (stripHeight l)).domRestrict (C.proj ∘ f ∘ chart l)) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (C.proj ∘ f ∘ chart l) (Strip (stripHeight l)) := by
  have h1 := chart_full hl
  have h2 := unchart_full hl
  let e : Strip (stripHeight l) ≃ₜ ↥halfPlane := {
    toFun := fun z => ⟨f (chart l z),hf (h1 z.property)⟩
    invFun := fun z => ⟨unchart l (k z),h2 (hk z.property)⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change unchart l (k (f (chart l z))) = z.val
      rw [L (h1 z.property),chart_left hl z.property]
    right_inv := by
      intro z
      apply Subtype.ext
      change f (chart l (unchart l (k z))) = z.val
      rw [chart_right hl (hk z.property),R z.property]
    continuous_toFun := ((df.continuousOn.comp (chart_hol l).continuous.continuousOn h1
      ).domRestrict.subtype_mk _)
    continuous_invFun := (((unchart_cont l).comp dk.continuousOn hk
      ).domRestrict.subtype_mk _) }
  exact ⟨C.covering.comp_homeomorph e,
    (C.holomorphic.comp df.mdifferentiableOn hf).comp (chart_hol _).mdifferentiableOn h1⟩

omit hX mX in
/-- A holomorphic strip covering whose real axis runs once around the
geodesic on [0,1]. The full strip is carried homeomorphically to the
upper half-plane by exponentiation and a holomorphic change of axis. -/
theorem cyclic_projection (g : ClosedGeodesic C) :
    ∃ (H : ℝ) (p : ℂ → X), 0 < H ∧ 2 * g.length * H = Real.pi ∧
      IsCoveringMap ((Strip H).domRestrict p) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p (Strip H) ∧
      ∀ t : ℝ, p t = g.path (g.length * t) := by
  obtain ⟨f,b,df,db,hf,hb,L,R,axis,_⟩ := line_normalized g.liftLine
  obtain ⟨cov,hol⟩ := axis_projection C g.pos df db hf hb L R
  have hl := g.pos
  refine ⟨stripHeight g.length, C.proj ∘ f ∘ chart g.length, ?_, ?_, cov, hol, ?_⟩
  · exact div_pos Real.pi_pos (by positivity)
  · exact mul_div_cancel₀ _ (by positivity)
  · intro t
    rw [Function.comp_apply,Function.comp_apply,chart_axis,axis]
    rfl

end Polar
end Collar

namespace External

omit hY mY in
/-- Hyperbolic geometry. The explicit model band of §6 is conformally
a periodic strip of the computed modulus, with the indicated core. -/
theorem collar_coordinate (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ) ω Y)
    (h : ClosedGeodesic D) (U : Set Y) (hc : IsModelCollar h U) :
    AnnulusChart h U (collarModulus h.length) :=
  Collar.Polar.model_chart h U hc

omit hX mX in
/-- Hyperbolic geometry. Normalize a lift of g along the real axis.
The strip length formula uses |dz|/(2 Im z) on the upper half-plane. -/
theorem cyclic_strip (_ : T2Space X) (_ : IsManifold 𝓘(ℂ) ω X) (g : ClosedGeodesic C) :
    ∃ (H : ℝ) (A : StripCover X H), 2 * g.length * H = Real.pi ∧
      ∀ t : ℝ, A.p t = g.path (g.length * t) := by
  rename_i hT hM
  obtain ⟨H,p,hH,scale,cov,hol,axis⟩ := Collar.Polar.cyclic_projection g
  let := hT
  let := hM
  have per := Collar.periodic_strip hH hol (by
    intro t
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, axis, axis, mul_add, mul_one]
    exact g.periodic _)
  exact ⟨H,⟨hH,p,cov,per,Collar.strip_inverse cov hol⟩,scale,axis⟩

end External
end

section
namespace Collar
namespace Polar
open scoped ComplexConjugate
open Complex

theorem cylinder_shift {l : ℝ} (hl : 0 < l) (z : ℂ) (k : ℤ) :
    cylinder l (chart l (z+k)) = cylinder l (chart l z) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,chart_period hl,ih]
  | pred i ih =>
    have h := chart_period hl (z + ((-(i:ℤ)-1 : ℤ) : ℂ))
    rw [Int.cast_sub,Int.cast_one,add_assoc,sub_add_cancel] at h
    rw [Int.cast_sub,Int.cast_one]
    exact h.symm.trans ih

theorem same_orbit {l : ℝ} (hl : 0 < l) {z w : ℂ} (hz : z ∈ halfPlane) (hw : w ∈ halfPlane) :
    (∃ k : ℤ, unchart l z = unchart l w + k) ↔ cylinder l z = cylinder l w := by
  constructor
  · rintro ⟨k,h⟩
    have e := cylinder_shift hl (unchart l w) k
    rwa [← h,chart_right hl hz,chart_right hl hw] at e
  · intro eq
    obtain ⟨n,h⟩ := (cylinder_second hl _ _).mp (congrArg Prod.snd eq)
    have nz := (show 0 < z.im from hz).trans_le (im_le_norm z)
    have nw := (show 0 < w.im from hw).trans_le (im_le_norm w)
    have e : z / (‖z‖ : ℂ) = w / (‖w‖ : ℂ) := congrArg Prod.fst eq
    have arg (a : ℂ) (p : 0 < ‖a‖) :
        ((-I)*(a / (‖a‖ : ℂ))).arg = (-I * a).arg := by
      rw [← mul_div_assoc, div_eq_mul_inv, mul_comm, ← ofReal_inv,
        Complex.arg_ofReal_mul (inv_pos.mpr p) _]
    have h' := congrArg (fun v => (-I*v).arg) e
    change (-I * (z / _)).arg = (-I * (w / _)).arg at h'
    rw [arg z nz, arg w nw] at h'
    refine ⟨n,Complex.ext ?_ ?_⟩
    · rw [add_re,intCast_re,unchart,unchart,div_ofReal_re,div_ofReal_re,
        Complex.log_re,Complex.log_re,norm_mul,norm_mul,norm_neg,norm_I,one_mul,one_mul]
      unfold logRadius at h
      field_simp
      linarith
    · rw [add_im,intCast_im,add_zero,unchart,unchart,div_ofReal_im,div_ofReal_im,
        Complex.log_im,Complex.log_im,h']

end Polar
end Collar
end


end Surface
end
