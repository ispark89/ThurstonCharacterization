/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FlatSpeed
public import Foundations.RiemannSurfaces.Flat.FlatLine
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
/-! # Flat cylinder comparison for a holomorphic lift

A periodic lift into a horizontal cylinder supplies the exact length estimate.
The area equality forces an affine lift of real slope. This is the nested
cylinder case, not the global homotopic-curve length theorem. -/
open Surface Surface.FiniteType Thurston Thurston.Sphere Set MeasureTheory Filter Topology Complex
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat

private theorem strip_open (h : ℝ) : IsOpen (strip h) :=
  isOpen_lt continuous_im.abs continuous_const

private theorem strip_convex (h : ℝ) : Convex ℝ (strip h) := by
  have e : strip h = Complex.imLm ⁻¹' Ioo (-(h/2)) (h/2) := by
    ext z
    change |z.im| < h/2 ↔ -(h/2) < z.im ∧ z.im < h/2
    exact abs_lt
  rw [e]
  exact (convex_Ioo _ _).linear_preimage Complex.imLm

private theorem lift_analytic {f : ℂ → ℂ} {h : ℝ}
    (hf : DifferentiableOn ℂ f (strip h)) {z : ℂ} (hz : z ∈ strip h) :
    AnalyticAt ℂ f z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(strip_open h).mem_nhds hz] with w hw
  exact hf.differentiableAt ((strip_open h).mem_nhds hw)

/-- A nonzero period of a holomorphic function bounds the length of every
horizontal period by the absolute size of that period. -/
theorem lifted_length {b c h : ℝ} (hb : 0 < b) (hc : 0 < c)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (strip h))
    (n : ℤ) (hn : n ≠ 0)
    (per : ∀ z ∈ strip h, f (z + b) = f z + (n : ℂ) * c)
    (y : ℝ) (hy : |y| < h/2) :
    c ≤ ∫ x in Ioo (0:ℝ) b, ‖deriv f (x+y*I)‖ := by
  let d : ℝ → ℂ := fun x => deriv f (x+y*I)
  have ha (x : ℝ) : AnalyticAt ℂ f (x+y*I) := lift_analytic hf (by simp [strip,hy])
  have ct : ContinuousOn d (uIcc 0 b) := by
    intro x hx
    exact ((ha x).deriv.continuousAt.comp (f := fun x : ℝ => (x:ℂ)+y*I)
      ((continuous_ofReal.add continuous_const).continuousAt (x := x))).continuousWithinAt
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => f (x+y*I)) (d x) x := by
    have q : HasDerivAt (fun w : ℂ => f (w+y*I)) (deriv f (x+y*I)) (x:ℂ) := by
      have hv := (ha x).differentiableAt.hasDerivAt
      simpa only [Function.comp_def,mul_one,id_eq] using hv.comp (x:ℂ)
        ((hasDerivAt_id (x:ℂ)).add_const (y*I))
    exact q.comp_ofReal
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ct.intervalIntegrable
  have eq : (∫ x in 0..b, d x) = (n : ℂ) * c := by
    rw [integ]
    have p := per (y*I) (by simp [strip,hy])
    simp only [ofReal_zero,zero_add]
    rw [add_comm (b:ℂ) (y*I),p,add_sub_cancel_left]
  have est := intervalIntegral.norm_integral_le_integral_norm (f := d) (μ := volume) hb.le
  rw [eq,intervalIntegral.integral_of_le hb.le,integral_Ioc_eq_integral_Ioo] at est
  change c ≤ ∫ x in Ioo 0 b, ‖d x‖
  apply le_trans _ est
  rw [norm_mul,Complex.norm_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  have nh : (1:ℝ) ≤ |(n:ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  nlinarith

private theorem speed_at {ρ : ℂ → ℝ} {a b r x y : ℝ} (pos : ∀ z, 0 ≤ ρ z)
    (hr : 0 < r) (hx : x ∈ Ioo 0 b) (hy : |y| < a)
    (h : ∀ᵐ v : ℝ, |v| < a → ∀ᵐ u : ℝ ∂volume.restrict (Ioo 0 b), ρ (u + v*I) = r)
    (ct : ContinuousAt (fun z => (ρ z)^2) (x + y*I)) : ρ (x + y*I) = r := by
  apply (sq_eq_sq₀ (pos _) hr.le).mp
  by_contra ne
  have cp : Continuous (fun w : ℝ × ℝ => (w.1 : ℂ) + w.2 * I) := by fun_prop
  have cg : ContinuousAt (fun w : ℝ × ℝ => (ρ (w.1 + w.2*I))^2) (x,y) :=
    ct.comp (x := (x,y)) (f := fun w : ℝ × ℝ => (w.1 : ℂ) + w.2*I)
      (g := fun z => (ρ z)^2) cp.continuousAt
  have bad : ({r^2} : Set ℝ)ᶜ ∈ 𝓝 ((ρ (x + y*I))^2) :=
    isClosed_singleton.isOpen_compl.mem_nhds ne
  have nh : {w : ℝ × ℝ | (ρ (w.1 + w.2*I))^2 ≠ r^2} ∈ 𝓝 (x,y) :=
    cg bad
  obtain ⟨U,u,V,v,sub⟩ := mem_nhds_prod_iff.mp nh
  have vm : {t : ℝ | |t| < a} ∈ 𝓝 y :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hy
  obtain ⟨t,ht,vt,at'⟩ := (Measure.dense_of_ae h).inter_nhds_nonempty (inter_mem v vm)
  have good := ae_imp_of_ae_restrict (ht at')
  obtain ⟨s,hs,us,bs⟩ := (Measure.dense_of_ae good).inter_nhds_nonempty
    (inter_mem u (isOpen_Ioo.mem_nhds hx))
  exact sub (a := (s,t)) ⟨us,vt⟩ (congrArg (fun w : ℝ => w^2) (hs bs))

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}

private theorem chart_germ (C : Cylinder P) (e : Coordinate X) (z : ℂ)
    (hz : z ∈ strip C.h) (he : C.g z ∈ e.val.source) :
    AnalyticAt ℂ (e.val ∘ C.g) z ∧
      ∀ᶠ w in 𝓝 z, w ∈ strip C.h ∧ C.g w ∈ e.val.source := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have op : IsOpen (strip C.h) := isOpen_lt continuous_im.abs continuous_const
  have g := C.hol.mdifferentiableAt (op.mem_nhds hz)
  have near : ∀ᶠ w in 𝓝 z, w ∈ strip C.h ∧ C.g w ∈ e.val.source :=
    inter_mem (op.mem_nhds hz) (g.continuousAt (e.val.open_source.mem_nhds he))
  refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_, near⟩
  filter_upwards [near] with w hw
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hw.2).comp w
      (C.hol.mdifferentiableAt (op.mem_nhds hw.1)))

private theorem strip_mem {x y h : ℝ} (hy : |y| < h/2) :
    ((x : ℂ) + y*I) ∈ strip h := by
  simp [strip,hy]

private theorem finite_ae {P : Set Y} (B : Cylinder P) (y : ℝ) (hy : |y| < B.h/2) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 B.c), B.g (x + y*I) ≠ OnePoint.infty := by
  let S := {x : ℝ | x ∈ Ioo 0 B.c ∧ B.g (x + y*I) = OnePoint.infty}
  have sub : S.Subsingleton := by
    intro x hx t ht
    obtain ⟨k,hk⟩ := (B.embedded _ (strip_mem hy) _ (strip_mem hy)).mp (hx.2.trans ht.2.symm)
    have re : x - k • B.c = t := by
      have eq := congrArg Complex.re hk
      simp [zsmul_eq_mul] at eq ⊢
      linarith
    obtain ⟨m,_,uniq⟩ := existsUnique_sub_zsmul_mem_Ico B.cpos x 0
    have hm : k = m := uniq _ (by dsimp only; rw [re, zero_add]; exact Ioo_subset_Ico_self ht.1)
    have h0 : 0 = m := uniq _ (by dsimp only; rw [zero_smul, sub_zero, zero_add]; exact Ioo_subset_Ico_self hx.1)
    simpa [hm.trans h0.symm] using re
  have ev : ∀ᵐ x : ℝ, x ∉ S :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using sub.measure_zero volume)
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ev.mono fun _ he hx bad => he ⟨hx,bad⟩)


private theorem derivative_composition (A B : Cylinder P) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (strip B.h))
    (maps : MapsTo f (strip B.h) (strip A.h))
    (agree : ∀ z ∈ strip B.h, B.g z = A.g (f z))
    (e : Coordinate X) {z : ℂ} (hz : z ∈ strip B.h) (he : B.g z ∈ e.val.source) :
    deriv (e.val ∘ B.g) z = deriv (e.val ∘ A.g) (f z) * deriv f z := by
  have ha := (chart_germ A e (f z) (maps hz) ((agree z hz) ▸ he)).1
  have d := ha.differentiableAt.hasDerivAt.comp z
    (hf.differentiableAt ((strip_open B.h).mem_nhds hz)).hasDerivAt
  apply (d.congr_of_eventuallyEq ?_).deriv
  filter_upwards [(strip_open B.h).mem_nhds hz] with w hw
  exact congrArg e.val (agree w hw)

private theorem norm_from_square {r a b d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h : a*b^2 = 1) (e : r^2 = a*(b*d)^2) : r = d := by
  apply (sq_eq_sq₀ hr hd).mp
  calc
    r^2 = a*(b*d)^2 := e
    _ = (a*b^2)*d^2 := by ring
    _ = d^2 := by rw [h,one_mul]

/-- In a horizontal coordinate the q-density is the norm of the derivative
of the coordinate change. This holds on every horizontal period almost
everywhere, including for polynomial sphere coordinates. -/
theorem lifted_density (M : Presentation X) (q : M.Form P)
    (A B : Cylinder P) (hA : M.horizontal q A)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (strip B.h))
    (maps : MapsTo f (strip B.h) (strip A.h))
    (agree : ∀ z ∈ strip B.h, B.g z = A.g (f z))
    (ρ : ℂ → ℝ) (pos : ∀ z, 0 ≤ ρ z) (dens : M.IsDensity q B ρ)
    (y : ℝ) (hy : |y| < B.h/2) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 B.c),
      ρ (x+y*I) = ‖deriv f (x+y*I)‖ := by
  cases M with
  | charts X =>
    apply Eventually.of_forall
    intro x
    let z : ℂ := x+y*I
    have hz : z ∈ strip B.h := strip_mem hy
    let e : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
    have he : B.g z ∈ e.val.source := mem_chart_source _ _
    have h := congrArg norm (hA (f z) (maps hz) e ((agree z hz) ▸ he))
    simp only [norm_mul,norm_pow,norm_one] at h
    have eq := dens z hz e he
    rw [derivative_composition A B f hf maps agree e hz he, norm_mul,agree z hz] at eq
    exact norm_from_square (pos z) (norm_nonneg _) h eq
  | polynomial =>
    filter_upwards [finite_ae B y hy] with x hx
    let z : ℂ := x+y*I
    have hz : z ∈ strip B.h := strip_mem hy
    let e : Coordinate Y := ⟨chartAt ℂ ((0:ℂ):Y),chart_mem_atlas _ _⟩
    have ev : e.val = south := chart_coe _
    have he : B.g z ∈ e.val.source := by rw [ev,south_source]; exact hx
    have ha : A.g (f z) ≠ OnePoint.infty := (agree z hz) ▸ hx
    have h := congrArg norm (hA (f z) (maps hz) ha)
    simp only [norm_mul,norm_pow,norm_one] at h
    have eq := dens z hz hx
    have d := derivative_composition A B f hf maps agree e hz he
    rw [ev] at d
    rw [d,norm_mul,agree z hz] at eq
    exact norm_from_square (pos z) (norm_nonneg _) h eq

/-- Equality of the derivative norm on almost every period forces the
holomorphic lift to be affine. The nonzero real period fixes the direction. -/
theorem lifted_affine {b c h : ℝ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (strip h)) (n : ℤ)
    (per : ∀ z ∈ strip h, f (z + b) = f z + (n : ℂ) * c)
    (speed : ∀ᵐ y : ℝ, |y| < h/2 →
      ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 b), ‖deriv f (x+y*I)‖ = c/b) :
    ∃ s : ℝ, 0 < |s| ∧ |s| * b = c ∧
      ∀ z ∈ strip h, f z = (s : ℂ)*z + f 0 := by
  let z₀ : ℂ := (b/2 : ℝ)
  have zr : z₀ ∈ {z : ℂ | z ∈ strip h ∧ z.re ∈ Ioo 0 b} := by
    simp [z₀,strip,half_pos hh,half_pos hb,half_lt_self hb]
  have op : IsOpen {z : ℂ | z ∈ strip h ∧ z.re ∈ Ioo 0 b} :=
    (strip_open h).inter (isOpen_Ioo.preimage continuous_re)
  have constant (z : ℂ) (hz : z ∈ strip h ∧ z.re ∈ Ioo 0 b) : ‖deriv f z‖ = c/b := by
    have ct : ContinuousAt (fun w => ‖deriv f w‖ ^ 2) z := by
      apply ((lift_analytic hf hz.1).deriv.continuousAt.norm.pow 2).congr
      exact Eventually.of_forall (fun w => by simp only [Pi.pow_apply])
    have e := speed_at (ρ := fun w => ‖deriv f w‖) (fun _ => norm_nonneg _)
      (div_pos hc hb) hz.2 (show |z.im| < h/2 from hz.1) speed
      (by simpa only [Pi.pow_apply,Complex.re_add_im] using ct)
    simpa only [Complex.re_add_im] using e
  have locally : IsLocalMax (norm ∘ deriv f) z₀ := by
    filter_upwards [op.mem_nhds zr] with w hw
    change ‖deriv f w‖ ≤ ‖deriv f z₀‖
    rw [constant w hw,constant z₀ zr]
  have df : AnalyticOnNhd ℂ (deriv f) (strip h) :=
    fun z hz => (lift_analytic hf hz).deriv
  have loc := Complex.eventually_eq_of_isLocalMax_norm
    (Complex.analyticAt_iff_eventually_differentiableAt.mp (df z₀ zr.1)) locally
  let k := deriv f z₀
  have dk : EqOn (deriv f) (fun _ => k) (strip h) :=
    df.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (strip_convex h).isPreconnected zr.1 loc
  have zero : (0:ℂ) ∈ strip h := by simp [strip,half_pos hh]
  have bz : (b:ℂ) ∈ strip h := by simp [strip,half_pos hh]
  let g : ℂ → ℂ := fun z => f z - k*z
  have hder (z : ℂ) (hz : z ∈ strip h) : HasDerivAt g 0 z := by
    have d := (lift_analytic hf hz).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id z).const_mul k)
    have d' : HasDerivAt (f - fun y => k*y) 0 z := by
      simpa only [id_eq,mul_one,dk hz,sub_self] using d
    apply d'.congr_of_eventuallyEq
    exact Eventually.of_forall (fun w => by simp only [g,Pi.sub_apply])
  have gd : DifferentiableOn ℂ g (strip h) :=
    fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  have eq (z : ℂ) (hz : z ∈ strip h) : f z = k*z+f 0 := by
    have glob := (strip_open h).is_const_of_deriv_eq_zero
      (strip_convex h).isPreconnected gd (fun z hz => (hder z hz).deriv) hz zero
    change f z - k*z = f 0 - k*0 at glob
    linear_combination glob
  have kv : k*(b:ℂ) = (n:ℂ)*c := by
    have h := per 0 zero
    rw [zero_add,eq b bz] at h
    linear_combination h
  have kim : k.im = 0 := by
    have im := congrArg Complex.im kv
    simp only [mul_im,ofReal_re,ofReal_im,intCast_im,mul_zero,zero_mul,add_zero,zero_add] at im
    exact (mul_eq_zero.mp im).resolve_right hb.ne'
  have kr : (k.re : ℂ) = k := by
    apply Complex.ext <;> simp [kim]
  have nk : |k.re| = c/b := by
    have e := constant z₀ zr
    change ‖k‖ = _ at e
    rwa [← kr,Complex.norm_real,Real.norm_eq_abs] at e
  refine ⟨k.re,by rw [nk]; exact div_pos hc hb,?_,?_⟩
  · rw [nk,div_mul_cancel₀ _ hb.ne']
  · intro z hz
    rw [kr]
    exact eq z hz

/-- The Grötzsch area inequality and straightness in its equality case
for a test cylinder represented by a holomorphic lift into the reference
horizontal cylinder with nonzero winding. No closed-leaf or maximality
hypothesis is needed in this nested case. -/
theorem groetzsch_of_lift [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] (M : Presentation X) (hp : P.Finite) (q : M.Form P)
    (A B : Cylinder P) (hA : M.horizontal q A)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (strip B.h))
    (maps : MapsTo f (strip B.h) (strip A.h))
    (agree : ∀ z ∈ strip B.h, B.g z = A.g (f z))
    (n : ℤ) (hn : n ≠ 0)
    (per : ∀ z ∈ strip B.h, f (z+B.c) = f z + (n:ℂ)*A.c) :
    B.modulus*A.c^2 ≤ M.area q B.region ∧
      (M.area q B.region = B.modulus*A.c^2 → B.StraightIn A) := by
  obtain ⟨ρ,m,pos,dens,int,le⟩ := flat_area M hp q B
  have d (y : ℝ) (hy : |y| < B.h/2) :=
    lifted_density M q A B hA f hf maps agree ρ pos dens y hy
  have lo (y : ℝ) (hy : |y| < B.h/2)
      (_ : IntegrableOn (fun x : ℝ => ρ (x+y*I)) (Ioo 0 B.c)) :
      A.c ≤ ∫ x in Ioo (0:ℝ) B.c, ρ (x+y*I) := by
    rw [integral_congr_ae (d y hy)]
    exact lifted_length B.cpos A.cpos f hf n hn per y hy
  obtain ⟨lb,sharp⟩ := flat_integral B A.cpos ρ m pos int lo
  refine ⟨lb.trans le,fun eq => ?_⟩
  have ae := sharp (le_antisymm (le.trans_eq eq) lb)
  have sp : ∀ᵐ y : ℝ, |y| < B.h/2 →
      ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 B.c), ‖deriv f (x+y*I)‖ = A.c/B.c := by
    filter_upwards [ae] with y hy h
    exact ((hy h).2.and (d y h)).mono fun _ v => v.2.symm.trans v.1
  obtain ⟨s,pos',scale,aff⟩ := lifted_affine B.cpos A.cpos B.hpos f hf n per sp
  refine ⟨s,f 0,pos',scale,fun z hz => ?_⟩
  rw [← aff z hz]
  exact ⟨maps hz,agree z hz⟩

/-! ## Equality before the global geodesic argument

Even without a lift into the reference cylinder, the length lower bound
forces the pullback differential on the test cylinder to have constant
nonzero complex coefficient. The global direction and the isotopy class
still have to be compared in the singular flat surface. -/

def chartPullback (q : QuadraticDifferential P) (B : Cylinder P)
    (e : Coordinate X) (z : ℂ) : ℂ :=
  q.coeff e (e.val (B.g z)) * deriv (e.val ∘ B.g) z ^ 2

private theorem chartPullback_eq (q : QuadraticDifferential P) (B : Cylinder P)
    (e a : Coordinate X) {z : ℂ} (hz : z ∈ strip B.h)
    (he : B.g z ∈ e.val.source) (ha : B.g z ∈ a.val.source) :
    chartPullback q B e z = chartPullback q B a z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have g := B.hol.mdifferentiableAt ((strip_open B.h).mem_nhds hz)
  have d := (chart_germ B e z hz he).1.differentiableAt
  have t : DifferentiableAt ℂ (a.val ∘ e.val.symm) (e.val (B.g z)) :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) a.property
        (by rwa [e.val.left_inv he])).comp _
        (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (e.val.map_source he)))
  have eq : (a.val ∘ B.g) =ᶠ[𝓝 z] (a.val ∘ e.val.symm) ∘ (e.val ∘ B.g) := by
    filter_upwards [g.continuousAt (e.val.open_source.mem_nhds he)] with w hw
    exact congrArg a.val (e.val.left_inv hw).symm
  unfold chartPullback
  rw [eq.deriv_eq,deriv_comp z t d,q.overlap e a _ he ha (B.avoids z hz),mul_pow]
  simp only [Function.comp_apply]
  ring

/-- The holomorphic pullback coefficient of a surface quadratic differential
by a strip parametrization. The choice of source chart cancels by the
quadratic transition rule. -/
def stripCoefficient (q : QuadraticDifferential P) (B : Cylinder P) (z : ℂ) : ℂ :=
  chartPullback q B ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩ z

theorem stripCoefficient_eq (q : QuadraticDifferential P) (B : Cylinder P)
    (e : Coordinate X) {z : ℂ} (hz : z ∈ strip B.h) (he : B.g z ∈ e.val.source) :
    stripCoefficient q B z =
      q.coeff e (e.val (B.g z)) * deriv (e.val ∘ B.g) z ^ 2 :=
  chartPullback_eq q B _ e hz (mem_chart_source _ _) he

theorem stripCoefficient_analytic (q : QuadraticDifferential P) (B : Cylinder P) :
    AnalyticOnNhd ℂ (stripCoefficient q B) (strip B.h) := by
  intro z hz
  let e : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
  have he : B.g z ∈ e.val.source := mem_chart_source _ _
  obtain ⟨a,near⟩ := chart_germ B e z hz he
  have c := q.analytic e _ (e.val.map_source he) (by rw [e.val.left_inv he]; exact B.avoids z hz)
  have ca : AnalyticAt ℂ (q.coeff e ∘ (e.val ∘ B.g)) z := c.comp (f := e.val ∘ B.g) a
  have d : AnalyticAt ℂ (chartPullback q B e) z := by
    apply (ca.mul (a.deriv.pow 2)).congr
    exact Eventually.of_forall (fun w => by simp only [chartPullback,Function.comp_apply,Pi.mul_apply,Pi.pow_apply])
  apply d.congr
  filter_upwards [near] with w hw
  exact (stripCoefficient_eq q B e hw.1 hw.2).symm

/-- The equality case of the length-area estimate on a general chart
surface first forces a constant, nonzero coefficient on the test strip.
The real horizontal direction is a separate global geometric question. -/
theorem constant_coefficient_of_length_bound [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] (hp : P.Finite) (q : QuadraticDifferential P)
    (B : Cylinder P) {c : ℝ} (hc : 0 < c)
    (lo : ∀ ρ : ℂ → ℝ, (∀ z, 0 ≤ ρ z) → (Presentation.charts X).IsDensity q B ρ →
      ∀ y : ℝ, |y| < B.h/2 →
        IntegrableOn (fun x : ℝ => ρ (x+y*I)) (Ioo 0 B.c) →
          c ≤ ∫ x in Ioo (0:ℝ) B.c, ρ (x+y*I)) :
    B.modulus*c^2 ≤ q.area B.region ∧
    (q.area B.region = B.modulus*c^2 →
      ∃ a : ℂ, ‖a‖ = (c/B.c)^2 ∧
        ∀ z ∈ strip B.h, stripCoefficient q B z = a) := by
  obtain ⟨ρ,m,pos,dens,int,le⟩ := flat_area (.charts X) hp q B
  obtain ⟨lb,sharp⟩ := flat_integral B hc ρ m pos int (lo ρ pos dens)
  refine ⟨lb.trans le, fun eq => ?_⟩
  have e : ∫ z in flatRect B, (ρ z)^2 = B.modulus*c^2 :=
    le_antisymm (le.trans_eq eq) lb
  have speed := (sharp e).mono fun _ h hy => (h hy).2
  let F := stripCoefficient q B
  have an : AnalyticOnNhd ℂ F (strip B.h) := stripCoefficient_analytic q B
  have speedNorm (z : ℂ) (hz : z ∈ strip B.h) : (ρ z)^2 = ‖F z‖ := by
    let a : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
    have ha : B.g z ∈ a.val.source := mem_chart_source _ _
    rw [show F z = _ from stripCoefficient_eq q B a hz ha,norm_mul,norm_pow]
    exact dens z hz a ha
  have normConst (z : ℂ) (hz : z ∈ flatRect B) : ‖F z‖ = (c/B.c)^2 := by
    have ct : ContinuousAt (fun z => (ρ z)^2) z := by
      apply (an z hz.1).continuousAt.norm.congr
      filter_upwards [(strip_open B.h).mem_nhds hz.1] with w hw
      exact (speedNorm w hw).symm
    have r := speed_at pos (div_pos hc B.cpos) hz.2 (show |z.im| < B.h/2 from hz.1)
      speed (by simpa only [Complex.re_add_im] using ct)
    rw [Complex.re_add_im] at r
    rw [← speedNorm z hz.1,r]
  let z₀ : ℂ := (B.c/2 : ℝ)
  have zmem : z₀ ∈ flatRect B := by
    simp [z₀,flatRect,strip,half_pos B.hpos,half_pos B.cpos,half_lt_self B.cpos]
  have op : IsOpen (flatRect B) :=
    (strip_open B.h).inter (isOpen_Ioo.preimage continuous_re)
  have mx : IsLocalMax (norm ∘ F) z₀ := by
    filter_upwards [op.mem_nhds zmem] with w hw
    change ‖F w‖ ≤ ‖F z₀‖
    rw [normConst _ hw,normConst _ zmem]
  have loc := Complex.eventually_eq_of_isLocalMax_norm
    (Complex.analyticAt_iff_eventually_differentiableAt.mp (an z₀ zmem.1)) mx
  refine ⟨F z₀,normConst _ zmem,?_⟩
  exact fun z hz => an.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (strip_convex B.h).isPreconnected zmem.1 loc hz

end RiemannSurface.Flat
end
