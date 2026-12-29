/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.LiftedComparison
public import Foundations.RiemannSurfaces.Flat.SingularChart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
/-! # Length of a path in a quadratic differential

The real-parameter speed computed in a complex chart is independent of
the chosen chart. This connects the length functional to the densities
already used in the Grötzsch area proof. -/
open Complex Surface Surface.FiniteType Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}

/-- Chart regularity for a real-parameter path at a specified parameter. -/
def ChartRegularAt (γ : ℝ → X) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧
    ∀ e : Coordinate X, γ t ∈ e.val.source → DifferentiableAt ℝ (e.val ∘ γ) t

/-- The singular-flat speed in one chart, for real-parameter paths. -/
def chartPathSpeed (q : QuadraticDifferential P) (γ : ℝ → X)
    (e : Coordinate X) (t : ℝ) : ℝ :=
  Real.sqrt (‖q.coeff e (e.val (γ t))‖ * ‖deriv (e.val ∘ γ) t‖^2)

omit [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem chartPathSpeed_nonneg (q : QuadraticDifferential P) (γ : ℝ → X)
    (e : Coordinate X) (t : ℝ) : 0 ≤ chartPathSpeed q γ e t :=
  Real.sqrt_nonneg _

/-- The transition rule for q makes the length density independent of charts. -/
theorem chartPathSpeed_eq (q : QuadraticDifferential P) (γ : ℝ → X)
    {t : ℝ} (reg : ChartRegularAt γ t) (hp : γ t ∉ P)
    (e a : Coordinate X) (he : γ t ∈ e.val.source) (ha : γ t ∈ a.val.source) :
    chartPathSpeed q γ e t = chartPathSpeed q γ a t := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have tr : DifferentiableAt ℂ (a.val ∘ e.val.symm) (e.val (γ t)) :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) a.property
        (by rwa [e.val.left_inv he])).comp _
        (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (e.val.map_source he)))
  have near : (a.val ∘ γ) =ᶠ[𝓝 t] (a.val ∘ e.val.symm) ∘ (e.val ∘ γ) := by
    filter_upwards [reg.1 (e.val.open_source.mem_nhds he)] with w hw
    exact congrArg a.val (e.val.left_inv hw).symm
  have dd := tr.hasDerivAt.comp t (reg.2 e he).hasDerivAt
  unfold chartPathSpeed
  rw [near.deriv_eq,dd.deriv,q.overlap e a _ he ha hp,norm_mul,norm_pow,norm_mul,mul_pow]
  ring_nf

/-- Intrinsic speed, computed in the chart at the path point.
The chart invariance statement requires regularity and avoidance of marked
points; the integrals below are used only with these hypotheses. -/
def pathSpeed (q : QuadraticDifferential P) (γ : ℝ → X) (t : ℝ) : ℝ :=
  chartPathSpeed q γ ⟨chartAt ℂ (γ t),chart_mem_atlas _ _⟩ t

theorem pathSpeed_eq (q : QuadraticDifferential P) (γ : ℝ → X) {t : ℝ}
    (reg : ChartRegularAt γ t) (hp : γ t ∉ P) (e : Coordinate X)
    (he : γ t ∈ e.val.source) :
    pathSpeed q γ t = chartPathSpeed q γ e t :=
  chartPathSpeed_eq q γ reg hp _ _ (mem_chart_source _ _) he

/-- Length of a real-parameter path on an oriented parameter interval.
The endpoint convention does not affect the integral. -/
def pathLength (q : QuadraticDifferential P) (γ : ℝ → X) (a b : ℝ) : ℝ :=
  ∫ t in Ioo a b, pathSpeed q γ t

/-- The speed is exactly the ordinary Euclidean speed of a developed
path, wherever the developing coordinate squares to q. -/
theorem pathSpeed_development (q : QuadraticDifferential P) (γ : ℝ → X)
    {t : ℝ} (reg : ChartRegularAt γ t) (hp : γ t ∉ P)
    (e : Coordinate X) (he : γ t ∈ e.val.source) (F : ℂ → ℂ)
    (hF : DifferentiableAt ℂ F (e.val (γ t)))
    (dq : (deriv F (e.val (γ t)))^2 = q.coeff e (e.val (γ t))) :
    pathSpeed q γ t = ‖deriv (F ∘ e.val ∘ γ) t‖ := by
  rw [pathSpeed_eq q γ reg hp e he]
  have dd := hF.hasDerivAt.comp t (reg.2 e he).hasDerivAt
  unfold chartPathSpeed
  rw [← dq,dd.deriv,norm_mul,norm_pow,← mul_pow,Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Euclidean endpoint displacement bounds q-length in a common
developing coordinate, for C¹ developed paths. The result requires no
injectivity of the developing map. -/
theorem pathLength_ge_developed_dist (q : QuadraticDifferential P) (γ : ℝ → X)
    {a b : ℝ} (ab : a ≤ b) (e : Coordinate X) (F : ℂ → ℂ)
    (reg : ∀ t ∈ Icc a b, ChartRegularAt γ t ∧ γ t ∉ P ∧ γ t ∈ e.val.source)
    (hol : ∀ t ∈ Icc a b, DifferentiableAt ℂ F (e.val (γ t)) ∧
      (deriv F (e.val (γ t)))^2 = q.coeff e (e.val (γ t)))
    (ct : ContinuousOn (deriv (F ∘ e.val ∘ γ)) (Icc a b)) :
    ‖F (e.val (γ b)) - F (e.val (γ a))‖ ≤ pathLength q γ a b := by
  let p := F ∘ e.val ∘ γ
  have dp (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt p (deriv p t) t :=
    ((hol t ht).1.hasDerivAt.comp t ((reg t ht).1.2 e (reg t ht).2.2).hasDerivAt).differentiableAt.hasDerivAt
  have ci : IntervalIntegrable (deriv p) volume a b :=
    (by rw [uIcc_of_le ab]; exact ct : ContinuousOn (deriv p) (uIcc a b)).intervalIntegrable
  have mp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => dp t (by rwa [uIcc_of_le ab] at ht)) ci
  have est := intervalIntegral.norm_integral_le_integral_norm
    (f := deriv p) (μ := volume) ab
  rw [mp,intervalIntegral.integral_of_le ab,integral_Ioc_eq_integral_Ioo] at est
  unfold pathLength
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun t => ‖deriv p t‖)
    (fun t ht => pathSpeed_development q γ (reg t (Ioo_subset_Icc_self ht)).1
      (reg t (Ioo_subset_Icc_self ht)).2.1 e (reg t (Ioo_subset_Icc_self ht)).2.2 F
      (hol t (Ioo_subset_Icc_self ht)).1 (hol t (Ioo_subset_Icc_self ht)).2)]
  exact est

/-- The horizontal real-parameter path of a conformally parametrized
cylinder is regular in all surface charts. -/
theorem cylinder_path_regular (B : Cylinder P) (y : ℝ) (hy : |y| < B.h/2)
    (t : ℝ) : ChartRegularAt (fun x : ℝ => B.g (x+y*I)) t := by
  let z : ℂ := t+y*I
  have hz : z ∈ strip B.h := by simp [z,strip,hy]
  have op : IsOpen (strip B.h) := isOpen_lt continuous_im.abs continuous_const
  have d := B.hol.mdifferentiableAt (op.mem_nhds hz)
  have ct : ContinuousAt (fun x : ℝ => (x:ℂ)+y*I) t :=
    (continuous_ofReal.add continuous_const).continuousAt
  refine ⟨d.continuousAt.comp (f := fun x : ℝ => (x:ℂ)+y*I) ct,?_⟩
  intro e he
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have dc := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property he).comp z d)
  have hd : HasDerivAt (fun w : ℂ => e.val (B.g (w+y*I)))
      (deriv (e.val ∘ B.g) z) (t:ℂ) := by
    simpa only [Function.comp_def,id_eq,mul_one] using dc.hasDerivAt.comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).add_const (y*I))
  exact hd.comp_ofReal.differentiableAt

/-- The speed of a real horizontal test path agrees with the density
of the quadratic differential pulled back to the strip. -/
theorem cylinder_path_speed (q : QuadraticDifferential P) (B : Cylinder P)
    (ρ : ℂ → ℝ) (pos : ∀ z, 0 ≤ ρ z) (dens : (Presentation.charts X).IsDensity q B ρ)
    (y : ℝ) (hy : |y| < B.h/2) (t : ℝ) :
    pathSpeed q (fun x : ℝ => B.g (x+y*I)) t = ρ (t+y*I) := by
  let z : ℂ := t+y*I
  have hz : z ∈ strip B.h := by simp [z,strip,hy]
  have op : IsOpen (strip B.h) := isOpen_lt continuous_im.abs continuous_const
  let e : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
  have he : B.g z ∈ e.val.source := mem_chart_source _ _
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have d := B.hol.mdifferentiableAt (op.mem_nhds hz)
  have dc := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property he).comp z d)
  have hd : HasDerivAt (fun w : ℂ => e.val (B.g (w+y*I)))
      (deriv (e.val ∘ B.g) z) (t:ℂ) := by
    simpa only [Function.comp_def,id_eq,mul_one] using dc.hasDerivAt.comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).add_const (y*I))
  have dd := hd.comp_ofReal.deriv
  rw [pathSpeed_eq q _ (cylinder_path_regular B y hy t) (B.avoids _ hz) e he]
  unfold chartPathSpeed
  change Real.sqrt (‖q.coeff e (e.val (B.g z))‖ * ‖deriv (fun x : ℝ => e.val (B.g (x+y*I))) t‖^2) = ρ z
  rw [dd,← dens z hz e he,Real.sqrt_sq (pos z)]

/-- The length functional is precisely the line integral used by the
existing length-area estimate. No additional choice of density is made. -/
theorem cylinder_path_length (q : QuadraticDifferential P) (B : Cylinder P)
    (ρ : ℂ → ℝ) (pos : ∀ z, 0 ≤ ρ z) (dens : (Presentation.charts X).IsDensity q B ρ)
    (y : ℝ) (hy : |y| < B.h/2) :
    pathLength q (fun x : ℝ => B.g (x+y*I)) 0 B.c =
      ∫ x in Ioo (0:ℝ) B.c, ρ (x+y*I) := by
  unfold pathLength
  exact integral_congr_ae (Eventually.of_forall (cylinder_path_speed q B ρ pos dens y hy))

end RiemannSurface.Flat
end
