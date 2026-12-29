/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FlatArea
public import Foundations.RiemannSurfaces.Flat.FlatIntegral

@[expose] public section
open Surface Surface.FiniteType
/-! # Equality of speeds on every horizontal leaf

The equality established by the integral estimate holds at every point
where the squared speed is continuous. In the polynomial presentation a
single lift of infinity may be present in the open period rectangle.
-/

open Surface Thurston Thurston.Sphere Set MeasureTheory Filter Topology
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
open Complex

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

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

private theorem open_strip (B : Cylinder P) : IsOpen (strip B.h) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

variable [IsManifold 𝓘(ℂ) ω X]

private theorem chart_speed (q : QuadraticDifferential P) (B : Cylinder P) (ρ : ℂ → ℝ)
    (dens : (Presentation.charts X).IsDensity q B ρ)
    (z : ℂ) (hz : z ∈ strip B.h) : ContinuousAt (fun w => (ρ w)^2) z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let e : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
  have he : B.g z ∈ e.val.source := mem_chart_source _ _
  have g := B.hol.mdifferentiableAt ((open_strip B).mem_nhds hz)
  have near := inter_mem ((open_strip B).mem_nhds hz)
    (g.continuousAt (e.val.open_source.mem_nhds he))
  have d : AnalyticAt ℂ (e.val ∘ B.g) z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [near] with w hw
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hw.2).comp w
        (B.hol.mdifferentiableAt ((open_strip B).mem_nhds hw.1)))
  have c := q.analytic e _ (e.val.map_source he) (by rw [e.val.left_inv he]; exact B.avoids z hz)
  apply ((c.continuousAt.comp_of_eq d.continuousAt rfl).norm.mul
    (d.deriv.continuousAt.norm.pow 2)).congr
  filter_upwards [near] with w hw
  exact (dens w hw.1 e hw.2).symm

open SphereQuadratic in
private theorem coeff_cont {P : Set Y} (q : SphereQuadratic.Q P) (z : ℂ)
    (avoid : (z : Y) ∉ P) : ContinuousAt (SphereQuadratic.coeff q) z := by
  by_cases hp : P.Finite
  · have no : z ∉ nodes hp := by rwa [mem_nodes hp]
    simp_rw [show coeff q = (fun w => q.val.eval w / ∏ a ∈ nodes hp, (w - a)) from
      funext (coeff_nodes hp q)]
    exact q.val.continuous.continuousAt.div (by fun_prop)
      (Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun e => no (e.symm ▸ ha))
  have deg := Polynomial.mem_degreeLT.mp q.property
  conv_rhs at deg => rw [Set.Infinite.ncard hp, Nat.zero_sub, Nat.cast_zero]
  have zero : q.val = 0 := by
    by_contra ne
    rw [Polynomial.degree_eq_natDegree ne] at deg
    exact not_lt_of_ge (Nat.cast_nonneg _) deg
  unfold coeff
  simp only [zero,Polynomial.eval_zero,zero_div]
  exact continuousAt_const

open SphereQuadratic in
private theorem poly_speed {P : Set Y} (q : SphereQuadratic.Q P) (B : Surface.FiniteType.Cylinder P)
    (ρ : ℂ → ℝ) (dens : Presentation.polynomial.IsDensity q B ρ)
    (z : ℂ) (hz : z ∈ strip B.h) (hn : B.g z ≠ OnePoint.infty) :
    ContinuousAt (fun w => (ρ w)^2) z := by
  let U := strip B.h ∩ B.g ⁻¹' south.source
  have op : IsOpen U := B.hol.continuousOn.isOpen_inter_preimage (open_strip B) south.open_source
  let f := south ∘ B.g
  have hu : z ∈ U := ⟨hz,by change B.g z ∈ south.source; rwa [south_source]⟩
  have back : (f z : Y) = B.g z := south.left_inv hu.2
  have an : AnalyticAt ℂ f z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [op.mem_nhds hu] with w hw
    have h := ((inCharts (f := B.g) (p := w) (q := ((0 : ℂ) : Y))
      (mem_chart_source ℂ w) (by rw [chart_coe]; exact hw.2)).mp
        (B.hol.mdifferentiableAt ((open_strip B).mem_nhds hw.1))).2
    rw [chart_coe] at h
    exact h
  have c := coeff_cont q (f z) (by rw [back]; exact B.avoids z hz)
  apply ((c.comp an.continuousAt).norm.mul (an.deriv.continuousAt.norm.pow 2)).congr
  filter_upwards [op.mem_nhds hu] with w hw
  have e : B.g w ∈ south.source := hw.2
  rw [south_source] at e
  exact (dens w hw.1 e).symm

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

/-- If equality of the horizontal speed holds almost everywhere on almost
every leaf, it holds almost everywhere on each leaf individually. -/
theorem all_speeds (M : Presentation X) {P : Set X} (q : M.Form P) (B : Cylinder P)
    (ρ : ℂ → ℝ) (pos : ∀ z, 0 ≤ ρ z) (dens : M.IsDensity q B ρ)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ y : ℝ, |y| < B.h/2 →
      ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 B.c), ρ (x + y*I) = c/B.c) :
    ∀ y : ℝ, |y| < B.h/2 →
      ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 B.c), ρ (x + y*I) = c/B.c := by
  intro y hy
  have hr := div_pos hc B.cpos
  cases M with
  | charts X =>
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact speed_at pos hr hx hy h (chart_speed q B ρ dens _ (strip_mem hy))
  | polynomial =>
    filter_upwards [ae_restrict_mem measurableSet_Ioo, finite_ae B y hy] with x hx hn
    exact speed_at pos hr hx hy h (poly_speed q B ρ dens _ (strip_mem hy) hn)

end RiemannSurface.Flat
end
