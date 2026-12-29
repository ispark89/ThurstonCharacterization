/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.PathLength
public import Foundations.RiemannSurfaces.Flat.TransverseDevelopment

/-! Exact lengths in regular natural developments and a calibration
estimate on any surface region admitting a single-valued primitive of
the square root of a quadratic differential. The latter does not claim
that such a primitive exists across odd-order zeros. -/
@[expose] public section
open Surface Surface.FiniteType Complex Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P}

omit [T2Space X] in
/-- A regular developed horizontal has speed one, independently of any
global injectivity or periodicity. -/
theorem NaturalDevelopment.horizontal_speed {D : Set ℂ} {f : ℂ → X}
    (nd : NaturalDevelopment q D f) (op : IsOpen D) {t y : ℝ}
    (hz : (t:ℂ)+(y:ℂ)*I ∈ D) :
    pathSpeed q (fun x : ℝ => f (x+y*I)) t = 1 := by
  let z := (t:ℂ)+(y:ℂ)*I
  let γ := fun x : ℝ => f (x+y*I)
  let e : Coordinate X := ⟨chartAt ℂ (f z),chart_mem_atlas _ _⟩
  have he : f z ∈ e.val.source := mem_chart_source _ _
  have d (a : Coordinate X) (ha : f z ∈ a.val.source) :
      HasDerivAt (a.val ∘ γ) (deriv (a.val ∘ f) z) t := by
    have an := analyticAt_chart_comp op nd.hol hz a ha
    have hd : HasDerivAt (fun w : ℂ => a.val (f (w+y*I)))
        (deriv (a.val ∘ f) z) (t:ℂ) := by
      simpa only [Function.comp_def,id_eq,mul_one] using an.differentiableAt.hasDerivAt.comp
        (t:ℂ) ((hasDerivAt_id (t:ℂ)).add_const (y*I))
    exact hd.comp_ofReal
  have reg : ChartRegularAt γ t := by
    refine ⟨?_,fun a ha => (d a ha).differentiableAt⟩
    exact (nd.hol.mdifferentiableAt (op.mem_nhds hz)).continuousAt.comp
      (f := fun x : ℝ => (x:ℂ)+y*I)
      (continuous_ofReal.add continuous_const).continuousAt
  rw [pathSpeed_eq q γ reg (nd.avoids z hz) e he]
  unfold chartPathSpeed
  rw [(d e he).deriv]
  have h := congrArg norm (nd.unit z hz e he)
  rw [norm_mul,norm_pow,norm_one] at h
  change Real.sqrt (‖q.coeff e (e.val (f z))‖ * ‖deriv (e.val ∘ f) z‖^2) = 1
  rw [h,Real.sqrt_one]

omit [T2Space X] in
theorem NaturalDevelopment.horizontal_length {D : Set ℂ} {f : ℂ → X}
    (nd : NaturalDevelopment q D f) (op : IsOpen D) {a b y : ℝ} (ab : a ≤ b)
    (seg : ∀ t ∈ Ioo a b, (t:ℂ)+(y:ℂ)*I ∈ D) :
    pathLength q (fun x : ℝ => f (x+y*I)) a b = b-a := by
  unfold pathLength
  rw [setIntegral_congr_fun measurableSet_Ioo
    (g := fun _ => (1:ℝ)) (fun t ht => nd.horizontal_speed op (seg t ht)),
    setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr ab)]

/-- A scalar primitive calibrates length on its whole domain, not merely
inside a single chart. Its differential squares to q away from the marks. -/
def PrimitiveOn (q : QuadraticDifferential P) (U : Set X) (F : X → ℂ) : Prop :=
    ∀ x ∈ U, x ∉ P → ∀ e : Coordinate X, x ∈ e.val.source →
      DifferentiableAt ℂ (F ∘ e.val.symm) (e.val x) ∧
      (deriv (F ∘ e.val.symm) (e.val x))^2 = q.coeff e (e.val x)

omit [T2Space X] in
theorem PrimitiveOn.path_speed {U : Set X} {F : X → ℂ} (prim : PrimitiveOn q U F)
    {γ : ℝ → X} {t : ℝ} (reg : ChartRegularAt γ t) (hp : γ t ∉ P) (hu : γ t ∈ U) :
    DifferentiableAt ℝ (F ∘ γ) t ∧ pathSpeed q γ t = ‖deriv (F ∘ γ) t‖ := by
  let e : Coordinate X := ⟨chartAt ℂ (γ t),chart_mem_atlas _ _⟩
  have he : γ t ∈ e.val.source := mem_chart_source _ _
  have f := prim (γ t) hu hp e he
  have ev : (F ∘ γ) =ᶠ[𝓝 t] (F ∘ e.val.symm) ∘ e.val ∘ γ := by
    filter_upwards [reg.1 (e.val.open_source.mem_nhds he)] with s hs
    exact congrArg F (e.val.left_inv hs).symm
  have df := f.1.hasDerivAt.comp t (reg.2 e he).hasDerivAt
  exact ⟨(df.congr_of_eventuallyEq ev).differentiableAt,
    by rw [ev.deriv_eq]; exact pathSpeed_development q γ reg hp e he _ f.1 f.2⟩

omit [T2Space X] in
/-- Any differentiable path across arbitrarily many charts in a region
with a single-valued primitive has length at least its developed endpoint
displacement. -/
theorem PrimitiveOn.length_bound {U : Set X} {F : X → ℂ} (prim : PrimitiveOn q U F)
    {γ : ℝ → X} {a b : ℝ} (ab : a ≤ b)
    (reg : ∀ t ∈ Icc a b, ChartRegularAt γ t ∧ γ t ∉ P ∧ γ t ∈ U)
    (ct : ContinuousOn (deriv (F ∘ γ)) (Icc a b)) :
    ‖F (γ b)-F (γ a)‖ ≤ pathLength q γ a b := by
  have speed (t : ℝ) (ht : t ∈ Icc a b) :=
    prim.path_speed (reg t ht).1 (reg t ht).2.1 (reg t ht).2.2
  have ci : IntervalIntegrable (deriv (F ∘ γ)) volume a b :=
    (by rw [uIcc_of_le ab]; exact ct : ContinuousOn (deriv (F ∘ γ)) (uIcc a b)).intervalIntegrable
  have val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (speed t (by rwa [uIcc_of_le ab] at ht)).1.hasDerivAt) ci
  have est := intervalIntegral.norm_integral_le_integral_norm
    (f := deriv (F ∘ γ)) (μ := volume) ab
  rw [val,intervalIntegral.integral_of_le ab,integral_Ioc_eq_integral_Ioo] at est
  unfold pathLength
  rw [setIntegral_congr_fun measurableSet_Ioo
    (g := fun t => ‖deriv (F ∘ γ) t‖) (fun t ht => (speed t (Ioo_subset_Icc_self ht)).2)]
  exact est

omit [T2Space X] in
/-- A developed segment is minimizing against all C¹ developed
competitors in a calibrated region with the same endpoints. -/
theorem PrimitiveOn.horizontal_minimizes {U : Set X} {F : X → ℂ} (prim : PrimitiveOn q U F)
    {D : Set ℂ} {f : ℂ → X} (nd : NaturalDevelopment q D f) (op : IsOpen D)
    {a b y : ℝ} (ab : a ≤ b)
    (seg : ∀ t ∈ Ioo a b, (t:ℂ)+(y:ℂ)*I ∈ D)
    (cal : F (f (b+y*I)) - F (f (a+y*I)) = (b-a:ℝ))
    {γ : ℝ → X} {c d : ℝ} (cd : c ≤ d)
    (reg : ∀ t ∈ Icc c d, ChartRegularAt γ t ∧ γ t ∉ P ∧ γ t ∈ U)
    (ct : ContinuousOn (deriv (F ∘ γ)) (Icc c d))
    (first : γ c = f (a+y*I)) (last : γ d = f (b+y*I)) :
    pathLength q (fun x : ℝ => f (x+y*I)) a b ≤ pathLength q γ c d := by
  have est := prim.length_bound cd reg ct
  rw [first,last,cal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] at est
  rw [nd.horizontal_length op ab seg]
  exact est

end RiemannSurface.Flat
