/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace

@[expose] public section
/-! # Existence of positive markings on the sphere

A local homeomorphism at zero has a lift on the logarithmic cover of a
punctured disk. The degree of this lift is an integer, and the inverse
germ shows that this integer is a unit. Thus one choice of orientation
of the range agrees with the given local orientation. The finite chart
is connected, so this sign works everywhere. -/
open Surface Thurston Thurston.Sphere Filter Topology Set
open scoped Manifold ContDiff Thurston.Sphere OnePoint ComplexConjugate

namespace Surface
noncomputable section
namespace Orientation

abbrev period : ℂ := 2 * ↑Real.pi * Complex.I

theorem exp_shift (z : ℂ) (k : ℤ) :
    Complex.exp (z + k * period) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Integer monodromy of a continuous lift. -/
theorem shift (F : ℂ → ℂ) (hc : Continuous F) (H : ℂ → ℂ)
    (eq : ∀ z, Complex.exp (F z) = H (Complex.exp z)) :
    ∃ n : ℤ, ∀ (z : ℂ) (k : ℤ), F (z + k * period) = F z + n * (k * period) := by
  have e : Complex.exp (F (0 + period)) = Complex.exp (F 0) := by
    rw [eq, eq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have h : (fun z => F (z + period)) = fun z => F z + n * period := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (hc.comp (continuous_id.add continuous_const))
      (hc.add continuous_const) ?_ (0 : ℂ) hn
    funext z
    apply Subtype.ext
    change Complex.exp (F (z + period)) = Complex.exp (F z + n * period)
    rw [exp_shift, eq, eq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have step (z : ℂ) : F (z + period) = F z + n * period := congrFun h z
  refine ⟨n, fun z k => ?_⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at *
    rw [add_mul, one_mul, ← add_assoc, step, ih]
    ring
  | pred i ih =>
    push_cast at *
    have t := step (z + (-(i:ℂ) - 1)*period)
    rw [show z + (-(i:ℂ) - 1)*period + period = z + -(i:ℂ)*period by ring, ih] at t
    linear_combination -t

def GermLift (f F : ℂ → ℂ) (n : ℤ) : Prop :=
  Continuous F ∧ (∀ (z : ℂ) (k : ℤ), F (z + k * period) = F z + n * (k * period)) ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : ℂ, Complex.exp z = w → Complex.exp (F z) = f w

/-- Extend a nonvanishing germ by radial retraction, then lift
the composite with the universal cover of the punctured plane. -/
theorem exists_lift (f : OpenPartialHomeomorph ℂ ℂ)
    (s : 0 ∈ f.source) (z : f 0 = 0) : ∃ (F : ℂ → ℂ) (n : ℤ), GermLift f F n := by
  obtain ⟨r, hr, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (f.open_source.mem_nhds s)
  let c := fun x : ℂ => ((r / max r ‖x‖ : ℝ) : ℂ) * x
  have mx (x : ℂ) : 0 < max r ‖x‖ := lt_of_lt_of_le hr (le_max_left _ _)
  have cc : Continuous c :=
    (Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.max continuous_norm) (fun x => (mx x).ne'))).mul continuous_id
  have cs (x : ℂ) : c x ∈ f.source := by
    apply ball
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖((r / max r ‖x‖ : ℝ) : ℂ) * x‖ ≤ r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr (mx x)),
        div_mul_eq_mul_div, div_le_iff₀ (mx x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have cn (x : ℂ) (hx : x ≠ 0) : f (c x) ≠ 0 := by
    intro h
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hr (mx x)).ne') hx
      (f.injOn (cs x) s (h.trans z.symm))
  let h : ContinuousMap ℂ {x : ℂ // x ≠ 0} :=
    ⟨fun t => ⟨f (c (Complex.exp t)), cn _ (Complex.exp_ne_zero _)⟩,
      (f.continuousOn.comp_continuous (cc.comp Complex.continuous_exp)
        (fun _ => cs _)).subtype_mk _⟩
  obtain ⟨F,⟨_,eq⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts h 0
    (Complex.log (h 0).val) (Subtype.ext (Complex.exp_log (h 0).property))
  have he (t : ℂ) : Complex.exp (F t) = f (c (Complex.exp t)) :=
    congrArg Subtype.val (congrFun eq t)
  obtain ⟨n,hn⟩ := shift F F.continuous (f ∘ c) he
  refine ⟨F,n,F.continuous,hn,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw t e
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [he, e, show c w = w by simp [c, max_eq_left hw.le, hr.ne']]


/-- A germ admitting a local inverse has degree a unit. Compare the
composite lift with the identity on a vertical line above a small circle. -/
theorem unit (f : OpenPartialHomeomorph ℂ ℂ) (s : 0 ∈ f.source) (z : f 0 = 0)
    {F : ℂ → ℂ} {n : ℤ} (hF : GermLift f F n) : n = 1 ∨ n = -1 := by
  have st : 0 ∈ f.symm.source := z ▸ f.map_source s
  have iz : f.symm 0 = 0 := by simpa only [z] using f.left_inv s
  obtain ⟨G,m,hG⟩ := exists_lift f.symm st iz
  have ft : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [z] using (f.continuousAt s).tendsto
  have E : ∀ᶠ w in 𝓝 (0:ℂ), ∀ x, Complex.exp x = w → Complex.exp (G (F x)) = w := by
    filter_upwards [hF.2.2, ft.eventually hG.2.2, f.open_source.mem_nhds s] with w a b c x hx
    exact (b _ (a x hx)).trans (f.left_inv c)
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp E
  let u : ℝ → ℂ := fun t => (↑(Real.log (ε/2)) : ℂ) + t * period
  have cu : Continuous u := by unfold u; fun_prop
  have identity (t : ℝ) : Complex.exp (G (F (u t))) = Complex.exp (u t) := by
    apply H _ _ rfl
    rw [dist_zero_right, Complex.norm_exp]
    have re : (u t).re = Real.log (ε/2) := by simp [u,period]
    rw [re, Real.exp_log (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp (identity 0)
  have e : (fun t => G (F (u t))) = fun t => u t + j * period := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (hG.1.comp (hF.1.comp cu))
      (cu.add continuous_const) ?_ (0:ℝ) hj
    funext t
    exact Subtype.ext ((identity _).trans (exp_shift _ _).symm)
  have h := congrFun e 1
  change G (F (u 1)) = u 1 + j * period at h
  have hu : u 1 = u 0 + (↑(1:ℤ) : ℂ) * period := by simp [u]
  rw [hu, hF.2.1, Int.cast_one, one_mul, hG.2.1, hj] at h
  have hper : period ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmn : (m:ℂ) * (n:ℂ) = 1 := by
    apply mul_right_cancel₀ hper
    linear_combination h
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one m (by rw [mul_comm]; exact_mod_cast hmn))

/-- Degree one makes the difference of the two logarithms single-valued. -/
theorem same {F f : ℂ → ℂ} (hF : GermLift f F 1) (zero : f 0 = 0) :
    SameOrientation 0 id f := by
  let L := fun w : ℂ => F (Complex.log w) - Complex.log w
  have desc (x y : ℂ) (e : Complex.exp x = Complex.exp y) : F x - x = F y - y := by
    obtain ⟨k,rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    rw [hF.2.1,Int.cast_one,one_mul,add_sub_add_right_eq_sub]
  refine ⟨L,?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hF.2.2] with w hw he
  have nw : w ≠ 0 := hw
  constructor
  · let b := fun t : ℂ => Complex.log (t / w) + Complex.log w
    have cb : ContinuousAt b w := by
      exact ((continuousAt_id.div_const w).clog
        (by change w / w ∈ Complex.slitPlane; rw [div_self nw]; exact Complex.one_mem_slitPlane)).add
          continuousAt_const
    apply ((hF.1.continuousAt.comp cb).sub cb).congr
    filter_upwards [continuousAt_id.eventually_ne nw] with t ht
    change t ≠ 0 at ht
    apply desc
    change Complex.exp (Complex.log (t / w) + Complex.log w) = Complex.exp (Complex.log t)
    rw [Complex.exp_add, Complex.exp_log nw, Complex.exp_log (div_ne_zero ht nw),
      Complex.exp_log ht, div_mul_cancel₀ _ nw]
  · simp only [zero, id_eq, sub_zero,L,Complex.exp_sub, he _ (Complex.exp_log nw),Complex.exp_log nw]
    exact (mul_div_cancel₀ _ nw).symm

theorem dichotomy (f : OpenPartialHomeomorph ℂ ℂ) (s : 0 ∈ f.source) (z : f 0 = 0) :
    SameOrientation 0 id f ∨ SameOrientation 0 id (conj ∘ f) := by
  obtain ⟨F,n,hF⟩ := exists_lift f s z
  rcases unit f s z hF with rfl | rfl
  · exact .inl (same hF z)
  right
  apply same (F := conj ∘ F) _ (by simp [z])
  refine ⟨Complex.continuous_conj.comp hF.1, ?_, ?_⟩
  · intro x k
    have h2 : conj (2:ℂ) = 2 := by simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal 2
    simp [Function.comp_apply, hF.2.1, period,h2]
  · filter_upwards [hF.2.2] with w h x hx
    simp [Complex.exp_conj, h x hx]

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace Plane S] [OrientedSurface S]

def test (c : S → ℂ) (x : S) := SameOrientation x (toC ∘ chartAt Plane x) c

theorem chart_test (c : S → ℂ) (a : OpenPartialHomeomorph S Plane)
    (ha : a ∈ atlas Plane S) (x : S) (ax : x ∈ a.source) :
    test c x ↔ SameOrientation x (toC ∘ a) c := by
  let b := chartAt Plane x
  have hb : b ∈ atlas Plane S := chart_mem_atlas _ _
  have bx : x ∈ b.source := mem_chart_source _ _
  have hm : a x ∈ (a.symm.trans b).source :=
    ⟨a.map_source ax, show a.symm (a x) ∈ b.source by rwa [a.left_inv ax]⟩
  have hs := (orientation_iff _).mp (OrientedSurface.compatible a ha b hb) (a x) hm
  have h : SameOrientation x (toC ∘ a) (toC ∘ b) := by
    refine (hs.chart a ax rfl).congr .rfl ?_
    filter_upwards [a.open_source.mem_nhds ax] with z hz
    exact congrArg (toC ∘ b) (a.left_inv hz)
  exact ⟨fun t => h.trans t, fun t => h.symm.trans t⟩

def center (a : OpenPartialHomeomorph S Plane) (p : S) : OpenPartialHomeomorph S ℂ :=
  (a.trans frame.symm.toHomeomorph.toOpenPartialHomeomorph).trans
    (Homeomorph.addRight (-(toC (a p)))).toOpenPartialHomeomorph

omit [ChartedSpace Plane S] [T2Space S] [SecondCountableTopology S] [OrientedSurface S] in
theorem center_zero (a : OpenPartialHomeomorph S Plane) (p : S) : center a p p = 0 :=
  add_neg_cancel _

theorem centered_test (c : S → ℂ) (a : OpenPartialHomeomorph S Plane)
    (ha : a ∈ atlas Plane S) (p x : S) (ax : x ∈ a.source) :
    test c x ↔ SameOrientation (center a p x) id (c ∘ (center a p).symm) := by
  let b := center a p
  have bx : x ∈ b.source := ⟨⟨ax,trivial⟩,trivial⟩
  rw [chart_test c a ha x ax]
  have eq (y : S) : b y - b x = toC (a y) - toC (a x) := add_sub_add_right_eq_sub _ _ _
  constructor
  · rintro ⟨L,hl⟩
    have h : SameOrientation x b c := by
      refine ⟨L,?_⟩
      filter_upwards [hl] with y hy
      exact ⟨hy.1,by rw [eq]; exact hy.2⟩
    refine (h.chart b.symm (b.map_source bx) (b.left_inv bx)).congr ?_ .rfl
    filter_upwards [b.open_target.mem_nhds (b.map_source bx)] with y hy
    exact b.right_inv hy
  · intro t
    have h : SameOrientation x b c := by
      refine (t.chart b bx rfl).congr .rfl ?_
      filter_upwards [b.open_source.mem_nhds bx] with y hy
      exact congrArg c (b.left_inv hy)
    obtain ⟨L,hl⟩ := h
    refine ⟨L,?_⟩
    filter_upwards [hl] with y hy
    exact ⟨hy.1,by rw [hy.2,eq]; rfl⟩

/-- The sign of a coordinate change is locally constant. -/
theorem nearby (c : OpenPartialHomeomorph S ℂ) (x : S) (hx : x ∈ c.source) :
    ∀ᶠ y in 𝓝 x, test c x ↔ test c y := by
  let a := chartAt Plane x
  have ha : a ∈ atlas Plane S := chart_mem_atlas _ _
  have ax : x ∈ a.source := mem_chart_source _ _
  let b := center a x
  have bx : x ∈ b.source := ⟨⟨ax,trivial⟩,trivial⟩
  have bz : b x = 0 := center_zero _ _
  let f := b.symm.trans c
  have fs : b x ∈ f.source :=
    ⟨b.map_source bx, show b.symm (b x) ∈ c.source by rwa [b.left_inv bx]⟩
  have bt : Tendsto b (𝓝 x) (𝓝 0) := by simpa only [bz] using (b.continuousAt bx).tendsto
  rw [bz] at fs
  filter_upwards [a.open_source.mem_nhds ax, bt.eventually (nearby_orientation_iff f fs)]
    with y ay h
  rw [centered_test c a ha x x ax, centered_test c a ha x y ay, center_zero]
  exact h

theorem either (c : OpenPartialHomeomorph S ℂ) (x : S) (hx : x ∈ c.source)
    (cx : c x = 0) : test c x ∨ test (conj ∘ c) x := by
  let a := chartAt Plane x
  have ha : a ∈ atlas Plane S := chart_mem_atlas _ _
  have ax : x ∈ a.source := mem_chart_source _ _
  let b := center a x
  have bx : x ∈ b.source := ⟨⟨ax,trivial⟩,trivial⟩
  have bz : b x = 0 := center_zero _ _
  let f := b.symm.trans c
  have fs : b x ∈ f.source :=
    ⟨b.map_source bx, show b.symm (b x) ∈ c.source by rwa [b.left_inv bx]⟩
  have fz : f (b x) = 0 := (congrArg c (b.left_inv bx)).trans cx
  rw [bz] at fs fz
  rw [centered_test c a ha x x ax, centered_test (conj ∘ c) a ha x x ax, center_zero]
  exact dichotomy f fs fz

/-- The finite chart of a marked sphere is connected. Propagate
compatibility at one point through the whole chart. -/
theorem propagate (m : S ≃ₜ Y) (x : S) (z : m x = ((0 : ℂ) : Y))
    (h : test (south ∘ m) x) : PositiveMarking m := by
  let c := m.toOpenPartialHomeomorph.trans south
  have hs (y : S) : y ∈ c.source ↔ m y ≠ OnePoint.infty := by
    change y ∈ m.toOpenPartialHomeomorph.source ∧ m y ∈ south.source ↔ _
    rw [south_source]
    exact ⟨fun t => t.2,fun t => ⟨trivial,t⟩⟩
  have conn : IsPreconnected c.source := by
    have e : c.source = Set.range (fun w : ℂ => m.symm (w : Y)) := by
      ext y
      rw [hs, OnePoint.ne_infty_iff_exists]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, m.symm_apply_eq.mpr hw⟩
      · rintro ⟨w, hw⟩
        exact ⟨w, m.symm_apply_eq.mp hw⟩
    rw [e]
    exact isPreconnected_range (m.symm.continuous.comp OnePoint.continuous_coe)
  change OrientedChart c
  apply (orientedChart_iff c).mpr
  intro a ha y ay cy
  have cx := (hs x).mpr (by rw [z]; exact OnePoint.coe_ne_infty _)
  have comp : test c x ↔ test c y :=
    conn.induction₂ (fun u v => test c u ↔ test c v)
      (fun u hu => (nearby c _ hu).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) cx cy
  exact (chart_test c a ha y ay).mp (comp.mp h)

end Orientation

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace Plane S]

/-- A sphere marking has one of two possible local signs at zero.
If necessary, conjugate the target, then use connectedness. -/
theorem External.positive_marking (_o : OrientedSurface S) (_sphere : Nonempty (S ≃ₜ Y)) :
    ∃ a : S ≃ₜ Y, PositiveMarking a := by
  let := _o
  obtain ⟨m⟩ := _sphere
  let x := m.symm ((0 : ℂ) : Y)
  have z : m x = ((0 : ℂ) : Y) := m.apply_symm_apply _
  let c := m.toOpenPartialHomeomorph.trans south
  have cx : x ∈ c.source := ⟨trivial, show m x ∈ south.source by
    rw [south_source, z]; exact OnePoint.coe_ne_infty _⟩
  have cz : c x = 0 := by change south (m x) = 0; rw [z, south_coe]
  rcases Orientation.either c x cx cz with h|h
  · exact ⟨m, Orientation.propagate m x z h⟩
  let t := Complex.conjCLE.toHomeomorph.onePointCongr
  have tcoe (w : ℂ) : t (w : Y) = ((conj w : ℂ) : Y) := rfl
  refine ⟨m.trans t, Orientation.propagate _ x ?_ ?_⟩
  · change t (m x) = _
    rw [z, tcoe, map_zero]
  · refine SameOrientation.congr h .rfl ?_
    filter_upwards [c.open_source.mem_nhds cx] with y hy
    have hn : m y ∈ south.source := hy.2
    rw [south_source] at hn
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hn
    change conj (south (m y)) = south (t (m y))
    rw [← hw, tcoe, south_coe, south_coe]

end
end Surface
