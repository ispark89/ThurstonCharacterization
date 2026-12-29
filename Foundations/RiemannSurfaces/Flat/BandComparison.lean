/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.PathLength
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section
/-! # Length estimates by transverse bands

This is the integration step of the geometric length argument for closed
geodesics (Strebel, §17). A band that is crossed from left to right
contributes at least its width to the length of the crossing path.
Disjoint crossing intervals allow the widths to be added. The lemma
also handles a sequence of finite families whose widths exhaust the
length of the reference geodesic.

The existence of such families in a cyclic cover, especially at singular
leaves, is not assumed as an axiom and is not proved in this file.
-/
open Complex Set MeasureTheory Filter Topology
open scoped Manifold ContDiff BigOperators
noncomputable section
namespace RiemannSurface.Flat

/-- A developed subarc crossing a band of prescribed width. A developing
coordinate may have to be continued through several charts. It is enough
that its speed agrees with the given flat speed on the crossing interval. -/
structure BandCrossing (speed : ℝ → ℝ) where
  a : ℝ
  b : ℝ
  ordered : a ≤ b
  width : ℝ
  nonneg : 0 ≤ width
  p : ℝ → ℂ
  differentiable : ∀ t ∈ Icc a b, DifferentiableAt ℝ p t
  continuousDeriv : ContinuousOn (deriv p) (Icc a b)
  speed_eq : ∀ t ∈ Ioo a b, speed t = ‖deriv p t‖
  crosses : width ≤ |(p b - p a).re|

namespace BandCrossing

variable {speed : ℝ → ℝ} (B : BandCrossing speed)

theorem displacement_le :
    ‖B.p B.b - B.p B.a‖ ≤ ∫ t in Ioo B.a B.b, speed t := by
  have ct : ContinuousOn (deriv B.p) (uIcc B.a B.b) := by
    rw [uIcc_of_le B.ordered]
    exact B.continuousDeriv
  have der := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (B.differentiable t (by rwa [uIcc_of_le B.ordered] at ht)).hasDerivAt)
    ct.intervalIntegrable
  have est := intervalIntegral.norm_integral_le_integral_norm
    (f := deriv B.p) (μ := volume) B.ordered
  rw [der,intervalIntegral.integral_of_le B.ordered,integral_Ioc_eq_integral_Ioo] at est
  rw [setIntegral_congr_fun measurableSet_Ioo B.speed_eq]
  exact est

/-- The horizontal displacement controls length even for an arbitrary
non-straight path in the developed band. -/
theorem width_le_length :
    B.width ≤ ∫ t in Ioo B.a B.b, speed t :=
  B.crosses.trans ((Complex.abs_re_le_norm _).trans B.displacement_le)

/-- If there is equality then the path's endpoints have the same
vertical developed coordinate. This is a necessary condition for
straightness of an extremal crossing. -/
theorem vertical_displacement_zero (eq : (∫ t in Ioo B.a B.b, speed t) = B.width) :
    (B.p B.b - B.p B.a).im = 0 := by
  let z := B.p B.b - B.p B.a
  have norm_eq : ‖z‖ = |z.re| := by
    refine le_antisymm ?_ (Complex.abs_re_le_norm z)
    exact (B.displacement_le.trans_eq eq).trans B.crosses
  have sq := Complex.sq_norm_sub_sq_re z
  rw [norm_eq, sq_abs, sub_self] at sq
  change z.im = 0
  exact sq_eq_zero_iff.mp sq.symm

/-- A continuous developed derivative with a fixed square is constant
on a crossing interval, since the two possible square roots form a
discrete set. -/
theorem const_deriv_of_sq (r : ℂ)
    (square : ∀ t ∈ Icc B.a B.b, (deriv B.p t)^2 = r^2) :
    ∃ u : ℂ, (u = r ∨ u = -r) ∧ ∀ t ∈ Icc B.a B.b, deriv B.p t = u := by
  let S : Set ℂ := {r,-r}
  have discre : IsDiscrete S := (Set.finite_singleton (-r)).insert r |>.isDiscrete
  have map : MapsTo (deriv B.p) (Icc B.a B.b) S := by
    intro t ht
    simpa [S] using (sq_eq_sq_iff_eq_or_eq_neg.mp (square t ht))
  obtain ⟨u,hu,h⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo discre B.continuousDeriv map
    (show S.Nonempty from ⟨r,by simp [S]⟩)
  exact ⟨u,by simpa [S] using hu,h⟩

/-- In a fixed direction, the width contribution is at most the
parameter time times the absolute real component of the square root.
This strengthens the ordinary width estimate used to identify the
direction in the equality case. -/
theorem width_le_real_component (r : ℂ)
    (square : ∀ t ∈ Icc B.a B.b, (deriv B.p t)^2 = r^2) :
    B.width ≤ (B.b-B.a)*|r.re| := by
  obtain ⟨u,hu,der⟩ := B.const_deriv_of_sq r square
  have ct : ContinuousOn (deriv B.p) (uIcc B.a B.b) := by
    rw [uIcc_of_le B.ordered]
    exact B.continuousDeriv
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (B.differentiable t (by rwa [uIcc_of_le B.ordered] at ht)).hasDerivAt)
    ct.intervalIntegrable
  have e : (∫ t in B.a..B.b, deriv B.p t) = (B.b-B.a) • u := by
    rw [intervalIntegral.integral_of_le B.ordered]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => der t (Ioc_subset_Icc_self ht))]
    simp [Real.volume_real_Ioc_of_le B.ordered]
  have displ := f.symm.trans e
  apply B.crosses.trans
  rw [displ,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,abs_mul,abs_of_nonneg (sub_nonneg.mpr B.ordered)]
  rcases hu with rfl|rfl <;> simp

end BandCrossing

/-- Add the contributions of finitely many disjoint crossing intervals.
The proof uses the nonnegative speed integral, not an assumed path
metric or a curvature theorem. -/
theorem band_width_sum_le {ι : Type*} [Fintype ι] (speed : ℝ → ℝ)
    {a b : ℝ} (nonneg : ∀ t, 0 ≤ speed t)
    (integrable : IntegrableOn speed (Ioo a b))
    (B : ι → BandCrossing speed)
    (sub : ∀ i, Ioo (B i).a (B i).b ⊆ Ioo a b)
    (disjoint : Pairwise fun i j => Disjoint (Ioo (B i).a (B i).b) (Ioo (B j).a (B j).b)) :
    ∑ i, (B i).width ≤ ∫ t in Ioo a b, speed t := by
  classical
  have s : ∑ i, (B i).width ≤ ∑ i, ∫ t in Ioo (B i).a (B i).b, speed t :=
    Finset.sum_le_sum fun i _ => (B i).width_le_length
  apply s.trans
  rw [← integral_iUnion_fintype (fun _ => measurableSet_Ioo) disjoint
    (fun i => integrable.mono_set (sub i))]
  exact setIntegral_mono_set integrable (Filter.Eventually.of_forall nonneg)
    (Filter.Eventually.of_forall (iUnion_subset sub))

/-- The sum of the time intervals in a disjoint collection of
crossings cannot exceed the time available. -/
theorem band_time_sum_le {ι : Type*} [Fintype ι] (speed : ℝ → ℝ)
    {a b : ℝ} (ab : a ≤ b) (B : ι → BandCrossing speed)
    (sub : ∀ i, Ioo (B i).a (B i).b ⊆ Ioo a b)
    (disjoint : Pairwise fun i j => Disjoint (Ioo (B i).a (B i).b) (Ioo (B j).a (B j).b)) :
    ∑ i, ((B i).b-(B i).a) ≤ b-a := by
  classical
  let f : ℝ → ℝ := fun _ => 1
  have int (s t : ℝ) (st : s ≤ t) : (∫ _ in Ioo s t, (1:ℝ)) = t-s := by
    rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr st)]
    simp
  have inte : IntegrableOn f (Ioo a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ab]
    exact intervalIntegrable_const

  have inte' (i : ι) : IntegrableOn f (Ioo (B i).a (B i).b) :=
    inte.mono_set (sub i)
  have union := setIntegral_mono_set (s := ⋃ i, Ioo (B i).a (B i).b)
    inte (Filter.Eventually.of_forall (fun _ => zero_le_one))
    (Filter.Eventually.of_forall (iUnion_subset sub))
  rw [integral_iUnion_fintype (fun _ => measurableSet_Ioo) disjoint inte'] at union
  dsimp [f] at union
  have formula (i : ι) := int (B i).a (B i).b (B i).ordered
  simp_rw [formula] at union
  rw [int a b ab] at union
  exact union

/-- Finite bands that exhaust the width of the reference closed
geodesic provide the sharp closed-geodesic length estimate. The
approximation hypothesis concerns actual crossing intervals and
developed paths; it is not the length inequality itself. -/
theorem length_of_exhausting_bands (speed : ℝ → ℝ)
    {a b c : ℝ} (nonneg : ∀ t, 0 ≤ speed t)
    (integrable : IntegrableOn speed (Ioo a b))
    (bands : ∀ ε > (0:ℝ), ∃ (n : ℕ) (B : Fin n → BandCrossing speed),
      (∀ i, Ioo (B i).a (B i).b ⊆ Ioo a b) ∧
      (Pairwise fun i j => Disjoint (Ioo (B i).a (B i).b) (Ioo (B j).a (B j).b)) ∧
      c - ε ≤ ∑ i, (B i).width) :
    c ≤ ∫ t in Ioo a b, speed t := by
  by_contra! lt
  let ε := (c - ∫ t in Ioo a b, speed t) / 2
  have hp : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨n,B,sub,pair,bd⟩ := bands ε hp
  have h := band_width_sum_le speed nonneg integrable B sub pair
  dsimp [ε] at bd
  linarith

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X}

open Surface Surface.FiniteType

/-- Width exhaustion for every equator in a test cylinder. The
remaining geometric task in Strebel's proof is to construct these
families of bands in the annular covering. -/
def EquatorsExhaustedByBands (q : QuadraticDifferential P) (B : Cylinder P) (c : ℝ) : Prop :=
  ∀ y : ℝ, |y| < B.h/2 → ∀ ε > (0:ℝ),
    ∃ (n : ℕ) (D : Fin n → BandCrossing (pathSpeed q (fun x : ℝ => B.g (x+y*I)))),
      (∀ i, Ioo (D i).a (D i).b ⊆ Ioo 0 B.c) ∧
      (Pairwise fun i j => Disjoint (Ioo (D i).a (D i).b) (Ioo (D j).a (D j).b)) ∧
      c - ε ≤ ∑ i, (D i).width

/-- The §17 width estimate plugs directly into the existing
Hubbard–Masur length–area proof, including constant pullback
coefficient in the equality case. -/
theorem area_of_exhausting_bands (hp : P.Finite) (q : QuadraticDifferential P)
    (B : Cylinder P) {c : ℝ} (hc : 0 < c) (bands : EquatorsExhaustedByBands q B c) :
    B.modulus*c^2 ≤ q.area B.region ∧
    (q.area B.region = B.modulus*c^2 →
      ∃ k : ℂ, ‖k‖ = (c/B.c)^2 ∧
        ∀ z ∈ strip B.h, stripCoefficient q B z = k) := by
  apply constant_coefficient_of_length_bound hp q B hc
  intro ρ pos dens y hy integrable
  let speed := pathSpeed q (fun x : ℝ => B.g (x+y*I))
  have eq (t : ℝ) : speed t = ρ (t+y*I) :=
    cylinder_path_speed q B ρ pos dens y hy t
  have ni : ∀ t, 0 ≤ speed t := fun t => (eq t).symm ▸ pos _
  have func : speed = (fun t : ℝ => ρ (t+y*I)) := funext eq
  have inte : IntegrableOn speed (Ioo 0 B.c) := by
    rw [func]
    exact integrable
  have h := length_of_exhausting_bands speed ni inte (bands y hy)
  rwa [func] at h

/-- The crossing developments are actual natural coordinates of q:
their squared derivatives are the pullback coefficient, not just
arbitrary paths with the same speed. -/
def EquatorsExhaustedByNaturalBands (q : QuadraticDifferential P)
    (B : Cylinder P) (c : ℝ) : Prop :=
  ∀ y : ℝ, |y| < B.h/2 → ∀ ε > (0:ℝ),
    ∃ (n : ℕ) (D : Fin n → BandCrossing (pathSpeed q (fun x : ℝ => B.g (x+y*I)))),
      (∀ i, Ioo (D i).a (D i).b ⊆ Ioo 0 B.c) ∧
      (Pairwise fun i j => Disjoint (Ioo (D i).a (D i).b) (Ioo (D j).a (D j).b)) ∧
      c - ε ≤ ∑ i, (D i).width ∧
      ∀ i t, t ∈ Icc (D i).a (D i).b →
        (deriv (D i).p t)^2 = stripCoefficient q B (t+y*I)

/-- The phase of the constant pullback coefficient in the area
equality case is forced to be positive real by the width exhaustion.
If the square root had nonzero imaginary component, each developed
crossing would gain strictly less width per unit time than the
constant speed. There is no need for a general flat strip theorem for
this part of the equality analysis. -/
theorem area_of_natural_bands (hp : P.Finite) (q : QuadraticDifferential P)
    (B : Cylinder P) {c : ℝ} (hc : 0 < c) (bands : EquatorsExhaustedByNaturalBands q B c) :
    B.modulus*c^2 ≤ q.area B.region ∧
    (q.area B.region = B.modulus*c^2 →
      ∀ z ∈ strip B.h, stripCoefficient q B z = ((c/B.c : ℝ) : ℂ)^2) := by
  have weaker : EquatorsExhaustedByBands q B c := by
    intro y hy ε εp
    obtain ⟨n,D,sub,disj,bd,_⟩ := bands y hy ε εp
    exact ⟨n,D,sub,disj,bd⟩
  obtain ⟨area,sharp⟩ := area_of_exhausting_bands hp q B hc weaker
  refine ⟨area,fun eq z hz => ?_⟩
  obtain ⟨k,kn,coeff⟩ := sharp eq
  let r := k^((2:ℂ)⁻¹)
  have rsq : r^2 = k := Complex.cpow_nat_inv_pow k (n := 2) (by decide)
  have nr : ‖r‖ = c/B.c := by
    have e : ‖r‖^2 = (c/B.c)^2 := by rw [← norm_pow,rsq,kn]
    exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg hc.le B.cpos.le)).mp e
  have width : c ≤ B.c*|r.re| := by
    by_contra! lt
    let ε := (c-B.c*|r.re|)/2
    have hp : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨n,D,sub,disj,bd,square⟩ := bands 0 (by simpa using half_pos B.hpos) ε hp
    have w : ∀ i : Fin n, (D i).width ≤ ((D i).b-(D i).a)*|r.re| := by
      intro i
      apply (D i).width_le_real_component r
      intro t ht
      rw [square i t ht,rsq]
      apply coeff
      simpa [strip] using half_pos B.hpos
    have le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => w i)
    rw [← Finset.sum_mul] at le
    have tm := band_time_sum_le _ B.cpos.le D sub disj
    simp only [sub_zero] at tm
    have total := mul_le_mul_of_nonneg_right tm (abs_nonneg r.re)
    dsimp [ε] at bd
    linarith
  have reEq : |r.re| = ‖r‖ := by
    apply le_antisymm (Complex.abs_re_le_norm r)
    rw [nr,div_le_iff₀ B.cpos,mul_comm]
    exact width
  have im0 : r.im = 0 := by
    have h := Complex.sq_norm_sub_sq_re r
    rw [← reEq, sq_abs, sub_self] at h
    exact sq_eq_zero_iff.mp h.symm
  have real : r = (r.re : ℂ) := by
    apply Complex.ext <;> simp [im0]
  have kr : k = ((c/B.c : ℝ) : ℂ)^2 := by
    have e : r.re^2 = (c/B.c)^2 := by
      rw [← sq_abs, reEq, nr]
    rw [← rsq,real,← Complex.ofReal_pow,e,Complex.ofReal_pow]
  exact (coeff z hz).trans kr

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X] in
/-- A cylinder with positive constant pullback coefficient admits a
horizontal parametrization for the *same* quadratic differential. -/
theorem horizontal_reparam_of_positive_coefficient
    (q : QuadraticDifferential P) (B : Cylinder P) {k : ℝ} (kp : 0 < k)
    (coeff : ∀ z ∈ strip B.h, stripCoefficient q B z = (k:ℂ)^2) :
    ∃ C : Cylinder P, q.horizontal C ∧ C.region = B.region ∧
      C.core = B.core ∧ C.c = k * B.c := by
  let t := k⁻¹
  have tp : 0 < t := inv_pos.mpr kp
  let d (z : ℂ) := z * (t : ℂ)
  have ne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tp.ne'
  have mem (z : ℂ) : d z ∈ strip B.h ↔ z ∈ strip (B.h/t) := by
    simp only [d, strip, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_pos tp]
    rw [← lt_div_iff₀ tp,div_right_comm]
  have emb (z : ℂ) (hz : z ∈ strip (B.h/t)) (v : ℂ) (hv : v ∈ strip (B.h/t)) :
      B.g (d z) = B.g (d v) ↔ ∃ n : ℤ, z = v + (n : ℂ) * ((B.c/t : ℝ) : ℂ) := by
    rw [B.embedded _ ((mem _).mpr hz) _ ((mem _).mpr hv)]
    refine exists_congr fun n => ?_
    dsimp only [d]
    rw [Complex.ofReal_div,← mul_div_assoc,← mul_left_inj' (a := z) ne,
      add_mul,div_mul_cancel₀ _ ne]
  have hd : Differentiable ℂ d := by unfold d; fun_prop
  let C : Cylinder P :=
    ⟨B.h/t,B.c/t,div_pos B.hpos tp,div_pos B.cpos tp,B.g ∘ d,
      B.hol.comp hd.mdifferentiable.mdifferentiableOn (fun z hz => (mem _).mpr hz),
      fun z hz => B.avoids _ ((mem _).mpr hz),emb⟩
  refine ⟨C,?_,?_,?_,?_⟩
  · intro z hz e he
    have a := (stripCoefficient_eq q B e ((mem _).mpr hz) he).symm.trans
      (coeff _ ((mem _).mpr hz))
    have b : deriv (e.val ∘ B.g) (d z) ≠ 0 := by
      intro eq
      simp [eq] at a
      exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr kp.ne')) a.symm
    have dd : HasDerivAt d (t:ℂ) z := by
      simpa using (hasDerivAt_id' z).mul_const (t:ℂ)
    change q.coeff e (e.val (B.g (d z))) * deriv ((e.val ∘ B.g) ∘ d) z ^ 2 = 1
    rw [deriv_comp z (differentiableAt_of_deriv_ne_zero b) (hd z),dd.deriv,mul_pow,
      ← mul_assoc,a]
    have kn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr kp.ne'
    simp [t,Complex.ofReal_inv,inv_pow,show (k:ℂ)^2 ≠ 0 from pow_ne_zero _ kn]
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨d z,(mem z).mpr hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have dz : d (z/t) = z := div_mul_cancel₀ _ ne
      exact ⟨z/t,(mem _).mp (dz.symm ▸ hz),congrArg B.g dz⟩
  · ext x
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x*t,by simp [C,d]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x/t,by simp [C,d,div_mul_cancel₀ _ ne]⟩
  · change B.c/t = k*B.c
    simp [t,div_eq_mul_inv,mul_comm]

/-- Under the geometric natural-band hypothesis, area equality already
gives a horizontal cylinder of circumference c with exactly the test
region and core. The independent topological/flat-geometric step
remaining is to identify that cylinder with a subcylinder of the
original maximal cylinder in its isotopy class. -/
theorem horizontal_of_natural_band_equality
    (hp : P.Finite) (q : QuadraticDifferential P) (B : Cylinder P)
    {c : ℝ} (hc : 0 < c) (bands : EquatorsExhaustedByNaturalBands q B c)
    (eq : q.area B.region = B.modulus*c^2) :
    ∃ C : Cylinder P, q.horizontal C ∧ C.region = B.region ∧
      C.core = B.core ∧ C.c = c := by
  obtain ⟨C,h,r,co,ci⟩ := horizontal_reparam_of_positive_coefficient q B
    (div_pos hc B.cpos) ((area_of_natural_bands hp q B hc bands).2 eq)
  refine ⟨C,h,r,co,?_⟩
  rw [ci,div_mul_cancel₀ _ B.cpos.ne']

end RiemannSurface.Flat
end
