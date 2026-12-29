/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

public import Foundations.HyperbolicSurfaces.Collar.CollarEstimates
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
/-!
# Douady–Hubbard Theorem 7.1, p. 283

The indices enumerate all the short geodesics upstairs **without**
multiplicity. Orientation and initial point play no role. A positive
cutoff is required because its reciprocal occurs in part (c).
-/

open Set
open scoped Manifold ContDiff
noncomputable section
namespace Surface

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

namespace Collar

/-- Y is identified holomorphically with X minus the specified finite set. -/
structure Filling (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] (P : Finset X) where
  incl : Y → X
  embedding : Topology.IsOpenEmbedding incl
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) incl
  image : Set.range incl = (↑P : Set X)ᶜ

variable {C : Cover X} {D : Cover Y} {P : Finset X}

/-- Free homotopy of g and the image of h, up to reversing orientation. -/
def ClassImage (f : Y → X) (g : ClosedGeodesic C) (h : ClosedGeodesic D) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∃ H : ContinuousMap (unitInterval × unitInterval) X,
      (∀ t, H (t, 0) = H (t, 1)) ∧
      (∀ s, H (0, s) = g.path (g.length * (s : ℝ))) ∧
      ∀ s, H (1, s) = f (h.path (ε * h.length * (s : ℝ)))

/-- Homotopy is in X. The intermediate loops may meet the filled points. -/
def Filling.SameClass (j : Filling Y P) (g : ClosedGeodesic C) (h : ClosedGeodesic D) : Prop :=
  ClassImage j.incl g h

/-- Exact enumeration by traces. In particular s can be zero. -/
structure ShortList (j : Filling Y P) (g : ClosedGeodesic C) (L : ℝ)
    {s : ℕ} (a : Fin s → ClosedGeodesic D) : Prop where
  short : ∀ i, (a i).length < L
  same : ∀ i, j.SameClass g (a i)
  distinct : Function.Injective (fun i => (a i).trace)
  exhaustive : ∀ h : ClosedGeodesic D, h.length < L → j.SameClass g h →
    ∃ i, h.trace = (a i).trace

/-- A conformal annulus with a prescribed core class. The first alternative
is the explicit band from §6. The other permits any embedded strip modulo
translation by one, including an off-centre slice of a cut band. -/
def AnnulusInClass (g : ClosedGeodesic C) (U : Set X) (m : ℝ) : Prop :=
  (IsModelCollar g U ∧ m = collarModulus g.length) ∨
  (0 < m ∧ ∃ u : ℂ → X,
    let V := {z : ℂ | |z.im| < m / 2}
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u V ∧ u '' V = U ∧
    (∀ z ∈ V, u (z + 1) = u z) ∧
    (∀ z ∈ V, ∀ w ∈ V, u z = u w → ∃ n : ℤ, z = w + n) ∧
    ∃ H : ContinuousMap (unitInterval × unitInterval) X,
      (∀ t, H (t, 0) = H (t, 1)) ∧
      (∀ s, H (0, s) = g.path (g.length * (s : ℝ))) ∧
      ∀ s, H (1, s) = u (s : ℝ))

/-- Parallel simple curves on a surface. The traces are required to be
disjoint upstairs, independently of the class after filling. -/
structure Parallel (j : Filling Y P) (g : ClosedGeodesic C)
    (t : Finset (ClosedGeodesic D)) : Prop where
  simple : ∀ h ∈ t, h.Simple
  same : ∀ h ∈ t, j.SameClass g h
  separate : ∀ h ∈ t, ∀ k ∈ t, h ≠ k → Disjoint h.trace k.trace

/-- A finite selection, with no maximality imposed. -/
structure Selection (j : Filling Y P) (g : ClosedGeodesic C) (L : ℝ)
    (t : Finset (ClosedGeodesic D)) : Prop where
  short : ∀ h ∈ t, h.length < L
  same : ∀ h ∈ t, j.SameClass g h
  distinct : Set.InjOn ClosedGeodesic.trace (t : Set (ClosedGeodesic D))

def Filling.identity (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Filling X (∅ : Finset X) :=
  ⟨id, Topology.IsOpenEmbedding.id, mdifferentiable_id, by simp⟩

theorem Filling.same_self (g : ClosedGeodesic C) :
    (Filling.identity X).SameClass g g := by
  have hc : Continuous g.path := C.covering.continuous.comp
    (g.liftLine.continuous.subtype_mk g.liftLine.upper)
  refine ⟨1, Or.inl rfl, ⟨fun z => g.path (g.length * (z.2 : ℝ)),
    hc.comp (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))⟩, ?_, ?_, ?_⟩
  · intro t
    change g.path (g.length * (0 : ℝ)) = g.path (g.length * (1 : ℝ))
    rw [mul_zero, mul_one]
    exact g.periodic.eq.symm
  · exact fun _ => rfl
  · intro s
    rw [one_mul]
    rfl

end Collar

open Collar

variable [hX : T2Space X] [hY : T2Space Y]
  [mX : IsManifold 𝓘(ℂ) ω X] [mY : IsManifold 𝓘(ℂ) ω Y]
  {P : Finset X} {C : Cover X} {D : Cover Y}

namespace Collar

open Topology
open scoped unitInterval

/-- A conformal embedding of strips modulo ℤ that winds once in the
target, in either orientation. -/
structure EssentialStrip (m H : ℝ) (u : ℂ → ℂ) : Prop where
  pos : 0 < m
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m)
  into : MapsTo u (Strip m) (Strip H)
  winds : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∀ z ∈ Strip m, u (z + 1) = u z + δ
  embedded : ∀ z ∈ Strip m, ∀ w ∈ Strip m, ∀ k : ℤ, u z = u w + k → ∃ n : ℤ, z = w + n

end Collar

section
open MeasureTheory Complex
open scoped ENNReal
namespace StripArea

def rect (m : ℝ) : Set ℂ :=
  measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo (-(m/2)) (m/2))

theorem rect_meas (m : ℝ) : MeasurableSet (rect m) :=
  (measurableSet_Ico.prod measurableSet_Ioo).preimage measurableEquivRealProd.measurable

theorem rect_mem {m : ℝ} {z : ℂ} (hz : z ∈ rect m) : z ∈ Strip m :=
  abs_lt.mpr hz.2

theorem rect_volume (m : ℝ) : volume (rect m) = ENNReal.ofReal m := by
  rw [rect, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo,
    show m/2 - -(m/2) = m by ring, sub_zero, ENNReal.ofReal_one, one_mul]

theorem rect_free {m : ℝ} {z w : ℂ} (hz : z ∈ rect m) (hw : w ∈ rect m)
    {k : ℤ} (he : z = w + k) : z = w := by
  have h : z.re = w.re + k := by rw [he, add_re, intCast_re]
  have hz1 : z.re ∈ Ico (0:ℝ) 1 := hz.1
  have hw1 : w.re ∈ Ico (0:ℝ) 1 := hw.1
  exact Complex.ext ((Int.fract_eq_self.mpr hz1).symm.trans
    (by rw [h, Int.fract_add_intCast, Int.fract_eq_self.mpr hw1])) (by simp [he])

theorem det_complex (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, normSq_apply]

variable {m H : ℝ} {u : ℂ → ℂ}

theorem rect_inj (ann : EssentialStrip m H u) : InjOn u (rect m) := by
  intro z hz w hw h
  obtain ⟨k,he⟩ := ann.embedded _ (rect_mem hz) _ (rect_mem hw) 0 (by simpa using h)
  exact rect_free hz hw he

theorem area_eq (ann : EssentialStrip m H u) :
    volume (u '' rect m) = ∫⁻ z in rect m, ENNReal.ofReal (‖deriv u z‖ ^ 2) := by
  let D := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv u z)).restrictScalars ℝ
  have d := mdifferentiableOn_iff_differentiableOn.mp ann.hol
  have df (z) (hz : z ∈ rect m) : HasFDerivWithinAt u (D z) (rect m) z := by
    have h := d.differentiableAt ((Strip.isOpen _).mem_nhds (rect_mem hz))
    exact (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (rect_meas m) df (rect_inj ann)]
  simp only [D,det_complex,abs_sq]

/-- A horizontal segment has image of length at least one. Its energy
dominates one by the pointwise inequality 2r ≤ r² + 1. -/
theorem horizontal (ann : EssentialStrip m H u) {y : ℝ} (hy : y ∈ Ioo (-(m/2)) (m/2)) :
    1 ≤ ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖deriv u (x + y * I)‖ ^ 2) := by
  let p : ℝ → ℂ := fun x => x + y * I
  let v : ℝ → ℂ := fun x => deriv u (p x)
  have hp (x : ℝ) : p x ∈ Strip m := by
    simp [p, Strip, abs_lt.mpr hy]
  have diff := mdifferentiableOn_iff_differentiableOn.mp ann.hol
  have da (x : ℝ) : HasDerivAt (u ∘ p) (v x) x := by
    have z := (diff.differentiableAt ((Strip.isOpen _).mem_nhds (hp x))).hasDerivAt
    have a : HasDerivAt (fun z : ℂ => z + y * I) 1 x := (hasDerivAt_id' _).add_const _
    have d := z.comp (x:ℂ) a
    rw [mul_one] at d
    exact d.comp_ofReal
  have cv : Continuous v := by
    have dc := (diff.deriv (Strip.isOpen _)).continuousOn
    exact dc.comp_continuous (by unfold p; fun_prop) hp
  have vi := cv.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have val : ‖∫ x in (0:ℝ)..1, v x‖ = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => da x) vi]
    obtain ⟨k,sgn,per⟩ := ann.winds
    simp only [Function.comp_apply, show p 1 = p 0 + 1 by simp [p,add_comm],
      per _ (hp _),add_sub_cancel_left]
    rcases sgn with rfl|rfl <;> simp
  have sq : Continuous (fun x => ‖v x‖ ^ 2) := cv.norm.pow _
  have si := sq.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have li := intervalIntegral.norm_integral_le_integral_norm (f := v) (μ := volume)
    (show (0:ℝ) ≤ 1 by norm_num)
  rw [val] at li
  have le := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
    (vi.norm.const_mul 2) (si.add intervalIntegrable_const)
    (fun x _ => show 2 * ‖v x‖ ≤ ‖v x‖ ^ 2 + 1 by nlinarith [sq_nonneg (‖v x‖-1)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add si intervalIntegrable_const,
    intervalIntegral.integral_const] at le
  norm_num at le
  have low : 1 ≤ ∫ x in (0:ℝ)..1, ‖v x‖ ^ 2 := by linarith
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at low
  have si' : IntegrableOn (fun x => ‖v x‖ ^ 2) (Ico 0 1) :=
    (sq.integrableOn_Icc).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal si'
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.one_le_ofReal.mpr low

/-- Integrating the horizontal lower bound over all heights gives the
area comparison on one half-open fundamental rectangle. -/
theorem lower (ann : EssentialStrip m H u) :
    ENNReal.ofReal m ≤ volume (u '' rect m) := by
  let E : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖deriv u z‖ ^ 2)
  have me : Measurable E := ((measurable_deriv u).norm.pow_const _).ennreal_ofReal
  have vp := volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  have area := vp.setLIntegral_comp_preimage (rect_meas m) me
  rw [area_eq ann]
  change ENNReal.ofReal m ≤ ∫⁻ z in rect m, E z
  rw [← area]
  change _ ≤ ∫⁻ z in Ico (0:ℝ) 1 ×ˢ Ioo (-(m/2)) (m/2),
    E (measurableEquivRealProd.symm z) ∂(volume.prod volume)
  rw [setLIntegral_prod_symm (fun z => E (measurableEquivRealProd.symm z)) (me.comp vp.measurable).aemeasurable]
  calc
    _ = ∫⁻ _y in Ioo (-(m/2)) (m/2), (1 : ℝ≥0∞) := by
      rw [setLIntegral_const,one_mul,Real.volume_Ioo,show m/2 - -(m/2) = m by ring]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      have e (x : ℝ) : measurableEquivRealProd.symm (x,y) = x + y * I := by
        apply Complex.ext <;> simp
      simp_rw [e]
      exact horizontal ann hy

theorem cover_bound {s : Set ℂ} (sub : s ⊆ Strip H) :
    volume s ≤ ∑' k : ℤ, volume (rect H ∩ ((fun z => z + (k:ℂ)) ⁻¹' s)) := by
  let cut (k : ℤ) := rect H ∩ ((fun z => z + (k:ℂ)) ⁻¹' s)
  let part (k : ℤ) := (fun z => z + ((-k:ℤ):ℂ)) ⁻¹' cut k
  have cov : s ⊆ ⋃ k, part k := by
    intro z hz
    let k := ⌊z.re⌋
    have eq : z + ((-k:ℤ):ℂ) + k = z := by simp
    refine mem_iUnion.mpr ⟨k, ?_, show z + ((-k:ℤ):ℂ) + k ∈ s from eq.symm ▸ hz⟩
    change (z + ((-k:ℤ):ℂ)).re ∈ Ico 0 1 ∧
      (z + ((-k:ℤ):ℂ)).im ∈ Ioo (-(H/2)) (H/2)
    simp only [sub_re, sub_im, intCast_im, intCast_re, Int.cast_neg, sub_zero, ← sub_eq_add_neg]
    exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,abs_lt.mp (sub hz)⟩
  refine (measure_mono cov).trans ((measure_iUnion_le _).trans ?_)
  exact tsum_le_tsum (fun k => (measure_preimage_add_right volume _ (cut k)).le)

/-- Integer translates of all lifted images are pairwise disjoint.
Cutting them against a single target rectangle bounds their total area. -/
theorem packing {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℂ → ℂ)
    (ann : ∀ i, EssentialStrip (m i) H (u i))
    (sep : ∀ i j, i ≠ j → ∀ z ∈ Strip (m i), ∀ w ∈ Strip (m j), ∀ k : ℤ,
      u i z ≠ u j w + k) :
    (∑ i, volume (u i '' rect (m i))) ≤ ENNReal.ofReal H := by
  let s (i : Fin n) := u i '' rect (m i)
  let cut (a : Fin n × ℤ) := rect H ∩ ((fun z => z + (a.2:ℂ)) ⁻¹' s a.1)
  have me (a : Fin n × ℤ) : MeasurableSet (cut a) := by
    have ca := (ann a.1).hol.continuousOn.mono (fun _ h => rect_mem h)
    have mi := (rect_meas _).image_of_continuousOn_injOn ca (rect_inj (ann a.1))
    exact (rect_meas H).inter (mi.preimage (measurable_id.add measurable_const))
  have disj : Pairwise (Function.onFun Disjoint cut) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ ne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨z,hz,ez⟩ : t + k ∈ s i := ht.2
    obtain ⟨w,hw,ew⟩ : t + l ∈ s j := ht'.2
    have e : u i z = u j w + ((k-l:ℤ):ℂ) := by
      rw [ez, ew, Int.cast_sub]
      ring
    by_cases ij : i = j
    · subst j
      obtain ⟨r,hr⟩ := (ann i).embedded z (rect_mem hz) w (rect_mem hw) (k-l) e
      have zw := rect_free hz hw hr
      subst w
      have kl : k = l := by exact_mod_cast add_left_cancel (ez.symm.trans ew)
      exact ne (by rw [kl])
    exact sep i j ij z (rect_mem hz) w (rect_mem hw) (k-l) e
  have sub (i : Fin n) : s i ⊆ Strip H := image_subset_iff.mpr
    (fun _ h => (ann i).into (rect_mem h))
  calc
    _ ≤ ∑ i : Fin n, ∑' k : ℤ, volume (cut (i,k)) :=
      Finset.sum_le_sum fun i _ => cover_bound (sub i)
    _ = ∑' a, volume (cut a) := by
      rw [tsum_prod (f := fun i k => volume (cut (i,k))), tsum_fintype]
    _ = volume (⋃ a, cut a) := (measure_iUnion disj me).symm
    _ ≤ volume (rect H) := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = _ := rect_volume _

end StripArea

end

namespace External

/-- Riemann surfaces. Grötzsch's inequality for essential subannuli of
a finite conformal cylinder. Work in strip coordinates on both sides.
No hyperbolic metric or map to a filled surface enters this input. -/
theorem groetzsch {H : ℝ} (hH : 0 < H) {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℂ → ℂ)
    (ann : ∀ i, EssentialStrip (m i) H (u i))
    (sep : ∀ i j, i ≠ j → ∀ z ∈ Strip (m i), ∀ w ∈ Strip (m j), ∀ k : ℤ,
      u i z ≠ u j w + k) :
    (∑ i, m i) ≤ H := by
  apply (ENNReal.ofReal_le_ofReal_iff hH.le).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (ann i).pos.le)]
  exact (Finset.sum_le_sum fun i _ => StripArea.lower (ann i)).trans
    (StripArea.packing m u ann sep)

end External

namespace Collar
open Topology
open scoped unitInterval

namespace StripCover

variable {H : ℝ} (A : StripCover X H)

def shift (k : ℤ) (z : Strip H) : Strip H := ⟨z.val + k, Strip.add_int z.property k⟩

theorem continuous_shift (k : ℤ) : Continuous (shift (H := H) k) :=
  (continuous_subtypeVal.add continuous_const).subtype_mk _

omit hX mX in
/-- The deck translation between endpoints of a lifted closed loop is
preserved when lifting a free homotopy. -/
theorem move_loop (B : ContinuousMap (I × I) X) (closed : ∀ t, B (t, 0) = B (t, 1))
    (α : ContinuousMap I (Strip H)) (base : ∀ s, B (0, s) = A.p (α s))
    {k : ℤ} (winding : α 1 = shift k (α 0)) :
    ∃ β : ContinuousMap I (Strip H), (∀ s, A.p (β s) = B (1, s)) ∧
      β 1 = shift k (β 0) := by
  let F := A.covering.liftHomotopy B α base
  have lift (z) : A.p (F z) = B z := congrFun (A.covering.liftHomotopy_lifts B α base) z
  have ends : (fun t => F (t, 1)) = fun t => shift k (F (t, 0)) := by
    refine A.covering.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      ((continuous_shift k).comp (F.continuous.comp (continuous_id.prodMk continuous_const))) ?_ 0 ?_
    · exact funext fun t => (lift (t,1)).trans ((closed t).symm.trans
        ((lift (t,0)).symm.trans (A.period _ (F (t,0)).property k).symm))
    · exact (A.covering.liftHomotopy_zero B α base 1).trans
        (winding.trans (congrArg (shift k) (A.covering.liftHomotopy_zero B α base 0).symm))
  exact ⟨⟨fun s => F (1, s), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun s => lift (1, s), congrFun ends 1⟩

omit hX mX hY mY in
/-- Both orientations of the core are allowed. In the reversed case,
reverse the given homotopy in the circle parameter, then translate
both endpoint loops by one full period. -/
theorem lift_core {g : ClosedGeodesic C}
    (core : ∀ t : ℝ, A.p t = g.path (g.length * t))
    {f : Y → X} {a : ClosedGeodesic D} (same : ClassImage f g a) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∃ β : ContinuousMap I (Strip H),
      (∀ s, A.p (β s) = f (a.path (a.length * (s : ℝ)))) ∧
      β 1 = shift k (β 0) := by
  obtain ⟨ε, sign, B, loop, first, last⟩ := same
  rcases sign with rfl | rfl
  · let α : ContinuousMap I (Strip H) :=
      ⟨fun s => ⟨((s : ℝ) : ℂ), Strip.real A.pos _⟩, by fun_prop⟩
    have base (s : I) : B (0, s) = A.p (α s) := (first s).trans (core s).symm
    have step : α 1 = shift 1 (α 0) := by
      apply Subtype.ext
      simp [α, shift]
    obtain ⟨β, lift, w⟩ := A.move_loop B loop α base step
    exact ⟨1, Or.inl rfl, β, fun s => by rw [lift, last, one_mul], w⟩
  · let α : ContinuousMap I (Strip H) :=
      ⟨fun s => ⟨Complex.ofReal (-(s : ℝ)), Strip.real A.pos _⟩, by fun_prop⟩
    let B' : ContinuousMap (I × I) X :=
      ⟨fun z => B (z.1, σ z.2), B.continuous.comp
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩
    have loop' (t : I) : B' (t, 0) = B' (t, 1) := by simpa [B'] using (loop t).symm
    have base (s : I) : B' (0, s) = A.p (α s) := by
      change B (0, σ s) = A.p (Complex.ofReal (-(s : ℝ)))
      rw [first, core, unitInterval.coe_symm_eq,
        show g.length * (1 - (s : ℝ)) = g.length * (-(s : ℝ)) + g.length by ring]
      exact g.periodic _
    have step : α 1 = shift (-1) (α 0) := by
      apply Subtype.ext
      simp [α, shift]
    obtain ⟨β, lift, w⟩ := A.move_loop B' loop' α base step
    refine ⟨-1, Or.inr rfl, β, ?_, w⟩
    intro s
    rw [lift]
    change B (1, σ s) = _
    rw [last, unitInterval.coe_symm_eq,
      show -1 * a.length * (1 - (s : ℝ)) = a.length * (s : ℝ) - a.length by ring]
    exact congrArg f (a.periodic.sub_eq _)

omit hX mX in
/-- Lift a periodic holomorphic map to the universal strip. The winding
on the real segment determines the deck rule on the whole strip by
uniqueness of lifts. Local inverse branches give holomorphicity. -/
theorem lift_strip {m : ℝ} (hm : 0 < m) (f : ℂ → X)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (Strip m))
    (period : ∀ z ∈ Strip m, f (z + 1) = f z)
    (β : ContinuousMap I (Strip H)) (line : ∀ s : I, A.p (β s) = f (s : ℝ))
    {k : ℤ} (winding : β 1 = shift k (β 0)) :
    ∃ v : ℂ → ℂ, MapsTo v (Strip m) (Strip H) ∧
      (∀ z ∈ Strip m, A.p (v z) = f z) ∧
      (∀ z ∈ Strip m, v (z + 1) = v z + k) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v (Strip m) := by
  classical
  let α : I → Strip m := fun s => ⟨((s : ℝ) : ℂ), Strip.real hm _⟩
  have ca : Continuous α := by unfold α; fun_prop
  let := (Strip.convex m).contractibleSpace ⟨_, (α 0).property⟩
  let := (Strip.isOpen m).locallyPathConnectedSpace
  let u : ContinuousMap (Strip m) X := ⟨_, hol.continuousOn.domRestrict⟩
  obtain ⟨F, ⟨start, lifted⟩, _⟩ :=
    A.covering.existsUnique_continuousMap_lifts u (α 0) (β 0) (line 0)
  have check (z : Strip m) : A.p (F z) = f z := congrFun lifted z
  have axis : F ∘ α = β := A.covering.eq_of_comp_eq (F.continuous.comp ca) β.continuous
    (funext fun t => (check (α t)).trans (line t).symm) 0 start
  have alpha_step : shift 1 (α 0) = α 1 := by apply Subtype.ext; simp [shift, α]
  have rule : F ∘ shift 1 = shift k ∘ F := by
    refine A.covering.eq_of_comp_eq (F.continuous.comp (continuous_shift 1))
      ((continuous_shift k).comp F.continuous) ?_ (α 0) ?_
    · funext z
      have translated : f (shift 1 z) = f z := by simpa [shift] using period z z.property
      exact (check (shift 1 z)).trans
        (translated.trans ((check z).symm.trans (A.period _ (F z).property k).symm))
    · rw [Function.comp_apply, alpha_step, Function.comp_apply, start]
      exact (congrFun axis 1).trans winding
  let v := fun z : ℂ => if hz : z ∈ Strip m then (F ⟨z,hz⟩).val else 0
  have eq (z : ℂ) (hz : z ∈ Strip m) : v z = (F ⟨z,hz⟩).val := dite_eq_left hz
  have inside : MapsTo v (Strip m) (Strip H) := fun z hz =>
    (eq z hz).symm ▸ (F ⟨z,hz⟩).property
  have lifts (z : ℂ) (hz : z ∈ Strip m) : A.p (v z) = f z := (congrArg _ (eq z hz)).trans (check _)
  refine ⟨v, inside, lifts, ?_, ?_⟩
  · intro z hz
    have hz' : z + 1 ∈ Strip m := by simpa using Strip.add_int hz 1
    rw [eq _ hz', eq _ hz]
    have h := congrArg Subtype.val (congrFun rule ⟨z, hz⟩)
    simpa [shift] using h
  · have cv : ContinuousOn v (Strip m) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (continuous_subtypeVal.comp F.continuous).congr (fun z => (eq z z.property).symm)
    intro z hz
    have nh := (Strip.isOpen m).mem_nhds hz
    obtain ⟨b, db, inv⟩ := A.inverse _ (inside hz)
    rw [lifts z hz] at db
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (db.comp z (hol.mdifferentiableAt nh)).congr_of_eventuallyEq
    filter_upwards [nh, (cv.continuousAt nh).eventually inv] with w hw ih
    rw [Function.comp_apply, ← lifts _ hw, ih]

omit hX mX hY mY in
/-- An annulus whose core maps into the right class has an essential
embedded lift to the cyclic cylinder. Embeddedness follows by projecting
a coincidence modulo ℤ and using injectivity of the original inclusion. -/
theorem lift_annulus {g : ClosedGeodesic C} (core : ∀ t : ℝ, A.p t = g.path (g.length * t))
    (j : Filling Y P) (a : ClosedGeodesic D) (same : j.SameClass g a)
    {U : Set Y} {m : ℝ} (chart : AnnulusChart a U m) :
    ∃ v : ℂ → ℂ, EssentialStrip m H v ∧ ∀ z ∈ Strip m, A.p (v z) ∈ j.incl '' U := by
  obtain ⟨hm, u, hol, im, per, emb, B, loop, first, last⟩ := chart
  obtain ⟨k, sign, β, line, w⟩ := A.lift_core core same
  let B' : ContinuousMap (I × I) X :=
    ⟨j.incl ∘ B, j.embedding.continuous.comp B.continuous⟩
  obtain ⟨γ, endpt, wc⟩ := A.move_loop B' (fun r => congrArg j.incl (loop r)) β
    (fun s => (congrArg j.incl (first s)).trans (line s).symm) w
  obtain ⟨v, inside, proj, step, dv⟩ := A.lift_strip hm (j.incl ∘ u)
    (j.holomorphic.comp_mdifferentiableOn hol) (fun z hz => congrArg j.incl (per z hz)) γ
    (fun s => (endpt s).trans (congrArg j.incl (last s))) wc
  refine ⟨v, ⟨hm, dv, inside, ⟨k, sign, step⟩, ?_⟩, ?_⟩
  · intro z hz q hq n he
    apply emb z hz q hq
    apply j.embedding.injective
    exact (proj _ hz).symm.trans ((congrArg A.p he).trans
      ((A.period _ (inside hq) n).trans (proj _ hq)))
  · intro z hz
    rw [proj _ hz, ← im]
    exact ⟨u z, ⟨z, hz, rfl⟩, rfl⟩

end StripCover
end Collar
section
omit hX mX
open Topology Filter Thurston
open scoped unitInterval
namespace Collar
namespace StripCover

variable {H : ℝ} (A : StripCover X H)

/-- On the strip, inverse branches agreeing after precomposition with
the covering agree on a neighborhood, since the projection is open. -/
theorem follows {z : ℂ} (hz : z ∈ Strip H) {P : X → Prop}
    (h : ∀ᶠ w in 𝓝 z, P (A.p w)) : ∀ᶠ y in 𝓝 (A.p z), P y := by
  let a : Strip H := ⟨z,hz⟩
  exact (eventually_map.mpr
    (continuous_subtypeVal.continuousAt (x := a) |>.eventually h)).filter_mono
      (A.covering.isOpenMap.nhds_le a)

/-- Each branch given pointwise in StripCover is holomorphic on a
neighborhood, by comparing its germ with those at neighboring points. -/
theorem inverse_near {z : ℂ} (hz : z ∈ Strip H) {b : X → ℂ}
    (inv : ∀ᶠ w in 𝓝 z, b (A.p w) = w) :
    ∀ᶠ y in 𝓝 (A.p z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b y := by
  apply A.follows hz
  filter_upwards [(Strip.isOpen H).mem_nhds hz, inv.eventually_nhds] with w hw iw
  obtain ⟨d,hd,id'⟩ := A.inverse w hw
  apply hd.congr_of_eventuallyEq
  apply A.follows hw
  filter_upwards [iw,id'] with t h h'
  exact h.trans h'.symm

/-- In coordinates, the projection is a continuous lift of the
identity through an analytic inverse branch. -/
theorem holomorphic [IsManifold 𝓘(ℂ) ω X] :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) A.p (Strip H) := by
  intro z hz
  have cp : ContinuousOn A.p (Strip H) :=
    continuousOn_iff_continuous_domRestrict.mpr A.covering.continuous
  have cz := cp.continuousAt ((Strip.isOpen H).mem_nhds hz)
  obtain ⟨b,_,inv⟩ := A.inverse z hz
  let a := chartAt ℂ (A.p z)
  have az : A.p z ∈ a.source := mem_chart_source _ _
  let h := a ∘ A.p
  let g := b ∘ a.symm
  have src : ∀ᶠ t in 𝓝 z, A.p t ∈ a.source := cz.eventually (a.open_source.mem_nhds az)
  have e : g ∘ h =ᶠ[𝓝 z] id := by
    filter_upwards [src, inv] with t ht it
    change b (a.symm (a (A.p t))) = t
    rw [a.left_inv ht, it]
  have diff : AnalyticAt ℂ g (h z) := by
    have ht : Tendsto a.symm (𝓝 (a (A.p z))) (𝓝 (A.p z)) := by
      simpa only [a.left_inv az] using (a.continuousAt_symm (a.map_source az)).tendsto
    have localDiff := A.inverse_near hz inv
    apply analyticAt_of_eventually_diff
    filter_upwards [a.open_target.mem_nhds (a.map_source az), ht.eventually localDiff]
      with t h₁ h₂
    have d := ((inCharts (f := b) (p := A.p z) (q := b (a.symm t)) (a.map_target h₁)
      (mem_chart_source _ _)).mp h₂).2
    rw [show chartAt ℂ (A.p z) (a.symm t) = t from a.right_inv h₁] at d
    exact d
  have hol : AnalyticAt ℂ h z := by
    apply analyticAt_lift (g := g) _ diff (analyticAt_id.congr e.symm)
    · filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with w hw eq
      exact fun he => hw (eq.symm.trans (he.trans e.self_of_nhds))
    · filter_upwards [src, (Strip.isOpen H).mem_nhds hz] with w hw hm
      exact (a.continuousAt hw).comp (cp.continuousAt ((Strip.isOpen H).mem_nhds hm))
  exact ((inCharts (f := A.p) (p := z) (q := A.p z) (mem_chart_source _ _) az).mpr
    ⟨cz,hol.differentiableAt⟩).mdifferentiableWithinAt

end StripCover
end Collar

/-- Reverse a free homotopy. In the negative orientation case one also
reverses the parameter on each closed loop. -/
theorem Collar.ClassImage.reverse {a b : ClosedGeodesic C} (same : ClassImage id a b) :
    ClassImage id b a := by
  obtain ⟨ε,sign,B,loop,base,last⟩ := same
  rcases sign with rfl | rfl
  · let R : ContinuousMap (I × I) X := ⟨fun z => B (σ z.1,z.2), B.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    refine ⟨1,Or.inl rfl,R,fun t => loop (σ t),?_,?_⟩
    · intro s
      simpa [R] using last s
    · intro s
      simpa [R] using base s
  · let R : ContinuousMap (I × I) X := ⟨fun z => B (σ z.1,σ z.2), B.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (unitInterval.continuous_symm.comp continuous_snd))⟩
    refine ⟨-1,Or.inr rfl,R,?_,?_,?_⟩
    · intro t
      simpa [R] using (loop (σ t)).symm
    · intro s
      change B (σ 0,σ s) = _
      rw [unitInterval.symm_zero,last,id_eq,unitInterval.coe_symm_eq,
        show -1 * b.length * (1 - (s:ℝ)) = b.length * s - b.length by ring]
      exact b.periodic.sub_eq _
    · intro s
      change B (σ 1,σ s) = _
      rw [unitInterval.symm_one,base,id_eq,unitInterval.coe_symm_eq,
        show a.length * (1 - (s:ℝ)) = -1 * a.length * s + a.length by ring]
      exact a.periodic _

namespace StripEstimate
open Filter

open Metric Topology
open scoped ComplexConjugate

def cayley (w z : ℂ) : ℂ := (z - w) / (z + conj w)

theorem denom {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) : z + conj w ≠ 0 := by
  have h : 0 < (z + conj w).re := by simp; linarith
  intro h₀
  simp [h₀] at h

theorem cayley_lt {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) : ‖cayley w z‖ < 1 := by
  rw [cayley, norm_div, div_lt_one (norm_pos_iff.mpr (denom hw hz))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im]
  linarith [mul_pos hw hz]

def half (z : ℂ) : ℂ := (1+z)/(1-z)

theorem sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at hz
  exact lt_irrefl _ hz

theorem half_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (half z).re := by
  rw [half, Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (sub_ne hz))
  have e : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply] at e
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  linarith

/-- Schwarz lemma in disk coordinates. For a shift by u on the strip,
test the point (exp (p*u) - 1)/(exp (p*u) + 1), where p times the strip height
is π. -/
theorem cayley_estimate {H p : ℝ} (hp : 0 < p) (eq : H * p = Real.pi)
    (f : ℂ → ℂ) (into : ∀ z ∈ Strip H, 0 < (f z).re)
    (hol : DifferentiableOn ℂ f (Strip H)) (x u : ℝ) (hu : 0 < u) :
    ‖cayley (f x) (f (x + u))‖ ≤ (Real.exp (p*u) - 1)/(Real.exp (p*u) + 1) := by
  let a : ℂ → ℂ := fun z => (x : ℂ) + Complex.log (half z) / (p : ℂ)
  have Hpos : 0 < H := pos_of_mul_pos_left (by rw [eq]; exact Real.pi_pos) hp.le
  have ain (z : ℂ) (hz : ‖z‖ < 1) : a z ∈ Strip H := by
    change |(a z).im| < H / 2
    have arg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (half_pos hz))
    simp only [a, Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_ofReal_im,
      Complex.log_im, abs_div, abs_of_pos hp]
    exact (div_lt_iff₀ hp).mpr (by linarith)
  have az : a 0 = x := by simp [a,half]
  have fx := into x (Strip.real Hpos x)
  let g := cayley (f x) ∘ f ∘ a
  have dg : DifferentiableOn ℂ g (ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    have d : DifferentiableAt ℂ half z :=
      (differentiableAt_const (1:ℂ) |>.add differentiableAt_id).div
        (differentiableAt_const (1:ℂ) |>.sub differentiableAt_id) (sub_ne hz')
    have da : DifferentiableAt ℂ a z :=
      (differentiableAt_const (x:ℂ)).add ((d.clog
        (Complex.mem_slitPlane_iff.mpr (Or.inl (half_pos hz')))).div_const _)
    have dh := (hol.differentiableAt ((Strip.isOpen H).mem_nhds (ain z hz'))).comp z da
    exact ((dh.sub (differentiableAt_const _)).div (dh.add (differentiableAt_const _))
      (denom fx (into _ (ain z hz')))).differentiableWithinAt
  have mg : MapsTo g (ball 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.mpr (cayley_lt fx (into _ (ain z (mem_ball_zero_iff.mp hz)))).le
  have gz : g 0 = 0 := by simp [g,cayley,az]
  let t := (Real.exp (p*u) - 1)/(Real.exp (p*u) + 1)
  have one : 1 < Real.exp (p*u) := Real.one_lt_exp_iff.mpr (mul_pos hp hu)
  have tn : ‖(t:ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    exact div_pos (sub_pos.mpr one) (by linarith)
  have tl : t < 1 := (div_lt_iff₀ (by linarith : 0 < Real.exp (p*u) + 1)).mpr (by linarith)
  have ht : half t = (Real.exp (p*u) : ℂ) := by
    have den : 1 - (t:ℂ) ≠ 0 := sub_ne (tn.trans_lt tl)
    rw [half, div_eq_iff den]
    have pos : 0 < Real.exp (p*u) + 1 := by linarith
    have nz : (↑(Real.exp (p*u)) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast pos.ne'
    unfold t
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
    field_simp
    ring
  have at' : a t = x + u := by
    change (x:ℂ) + Complex.log (half t) / (p:ℂ) = _
    rw [ht, ← Complex.ofReal_log (Real.exp_pos (p*u)).le, Real.log_exp, Complex.ofReal_mul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have est := Complex.norm_le_norm_of_mapsTo_ball dg mg gz (tn.trans_lt tl)
  simpa only [g,Function.comp_apply,at',tn] using est

theorem norm_mult (a : ℝ) (ha : 1 < a) (w : ℂ) :
    ‖cayley w (a * w)‖ = (a - 1)*‖w‖ / ‖a*w + conj w‖ := by
  rw [cayley, norm_div, show (a:ℂ) * w - w = (↑(a - 1) : ℂ) * w by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ha)]

theorem mult_lower (a : ℝ) (ha : 1 < a) {w : ℂ} (hw : 0 < w.re) :
    (a - 1)/(a + 1) ≤ ‖cayley w (a * w)‖ := by
  have pa : 0 < a := by linarith
  have p : 0 < ((a:ℂ)*w).re := by simpa using mul_pos pa hw
  rw [norm_mult a ha, div_le_div_iff₀ (by linarith : 0 < a+1)
    (norm_pos_iff.mpr (denom hw p)), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha.le)
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pa, Complex.norm_conj]
  exact le_of_eq (by ring)

/-- Equality in the lower bound forces w to lie on the positive real ray. -/
theorem mult_real (a : ℝ) (ha : 1 < a) {w : ℂ} (hw : 0 < w.re)
    (bound : ‖cayley w (a * w)‖ ≤ (a - 1)/(a + 1)) : w.im = 0 := by
  have pa : 0 < a := by linarith
  have p : 0 < ((a:ℂ)*w).re := by simpa using mul_pos pa hw
  rw [norm_mult a ha, div_le_div_iff₀ (norm_pos_iff.mpr (denom hw p))
    (by linarith : 0 < a+1), mul_assoc, mul_le_mul_iff_right₀ (sub_pos.mpr ha)] at bound
  have e := pow_le_pow_left₀ (by positivity) bound 2
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at e
  simp only [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at e
  by_contra h
  linarith [mul_pos pa (sq_pos_of_ne_zero h)]

/-- A winding ±1 map does not increase strip height in the source.
At equal heights its real axis maps to the real axis. -/
theorem compare {m H : ℝ} (hm : 0 < m) (hH : 0 < H)
    (v : ℂ → ℂ) (into : MapsTo v (Strip m) (Strip H))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v (Strip m))
    (k : ℤ) (sign : k = 1 ∨ k = -1) (per : ∀ z ∈ Strip m, v (z + 1) = v z + k) :
    m ≤ H ∧ (m = H → ∀ x : ℝ, (v x).im = 0) := by
  let p := Real.pi / m
  let q := Real.pi / H
  have hp : 0 < p := div_pos Real.pi_pos hm
  have hq : 0 < q := div_pos Real.pi_pos hH
  have ep : m * p = Real.pi := mul_div_cancel₀ _ hm.ne'
  have eq : H * q = Real.pi := mul_div_cancel₀ _ hH.ne'
  let g := fun z : ℂ => (q:ℂ) * (k * v z)
  have angle (z : ℂ) (hz : z ∈ Strip m) : |(g z).im| < Real.pi / 2 := by
    have h : |(v z).im| < H / 2 := into hz
    have e : |(g z).im| = q * |(v z).im| := by
      rcases sign with rfl | rfl <;> simp [g, abs_mul, abs_of_pos hq]
    rw [e]
    linarith [mul_lt_mul_of_pos_left h hq]
  let f := Complex.exp ∘ g
  have pos (z : ℂ) (hz : z ∈ Strip m) : 0 < (f z).re := by
    rw [show f z = Complex.exp (g z) from rfl, Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (angle z hz)))
  have diff : DifferentiableOn ℂ f (Strip m) := by
    have d := mdifferentiableOn_iff_differentiableOn.mp hol
    exact (d.const_mul (k:ℂ) |>.const_mul (q:ℂ)).cexp
  have test (x : ℝ) :
      ‖cayley (f x) (Real.exp q * f x)‖ ≤ (Real.exp p - 1)/(Real.exp p + 1) := by
    have h := cayley_estimate hp ep f pos diff x 1 (by norm_num)
    rw [mul_one, Complex.ofReal_one] at h
    have e : g (x + 1) = (q:ℂ) + g x := by
      unfold g
      rw [per _ (Strip.real hm x)]
      rcases sign with rfl | rfl <;> push_cast <;> ring
    rw [show f (x+1) = Real.exp q * f x by
      change Complex.exp (g (x+1)) = _ * Complex.exp (g x)
      rw [e,Complex.exp_add,Complex.ofReal_exp]] at h
    exact h
  constructor
  · have h := (mult_lower _ (Real.one_lt_exp_iff.mpr hq)
      (pos _ (Strip.real hm 0))).trans (test 0)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    have le := Real.exp_le_exp.mp (show Real.exp q ≤ Real.exp p by linarith)
    exact (div_le_div_iff_of_pos_left Real.pi_pos hH hm).mp le
  · intro eqm x
    have h := test x
    rw [show p = q by unfold p q; rw [eqm]] at h
    have e : (Complex.exp (g x)).im = 0 := mult_real _ (Real.one_lt_exp_iff.mpr hq)
      (pos _ (Strip.real hm x)) h
    have a := abs_lt.mp (angle _ (Strip.real hm x))
    rw [Complex.exp_im, mul_eq_zero, or_iff_right (Real.exp_pos _).ne',
      Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at e
    rcases sign with rfl | rfl <;> simpa [g,hq.ne'] using e

theorem real_bound {p x y t : ℝ}
    (hp : 0 < p)
    (h : ‖cayley (Real.exp (p*x)) (Real.exp (p*y))‖ ≤
      (Real.exp (p*t) - 1)/(Real.exp (p*t) + 1)) : y ≤ x + t := by
  have a : 0 < Real.exp (p*y) + Real.exp (p*x) := by positivity
  rw [cayley, Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_add, norm_div,
      Complex.norm_of_nonneg a.le, Complex.norm_real, Real.norm_eq_abs,
      div_le_div_iff₀ a (by positivity)] at h
  have e := (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans h
  apply (mul_le_mul_iff_right₀ hp).mp
  apply Real.exp_le_exp.mp
  rw [mul_add,Real.exp_add]
  linarith

/-- Once the real axis is invariant, Schwarz–Pick restricts its map to a
nonexpanding one. A shift by one therefore determines the entire map. -/
theorem affine {H : ℝ} (hH : 0 < H)
    (v : ℂ → ℂ) (into : MapsTo v (Strip H) (Strip H))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v (Strip H))
    (k : ℤ) (sign : k = 1 ∨ k = -1) (per : ∀ z ∈ Strip H, v (z + 1) = v z + k) :
    ∃ c : ℝ, ∀ z ∈ Strip H, v z = (k:ℂ) * (z + c) := by
  let w := fun z : ℂ => (k:ℂ) * v z
  let p := Real.pi / H
  have hp : 0 < p := div_pos Real.pi_pos hH
  have ep : H * p = Real.pi := mul_div_cancel₀ _ hH.ne'
  have iw := (compare hH hH v into hol k sign per).2 rfl
  let r := fun t : ℝ => (w t).re
  have wr (x : ℝ) : w x = (r x : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rcases sign with rfl | rfl <;> simp [w, iw x]
  have dw : DifferentiableOn ℂ w (Strip H) :=
    (mdifferentiableOn_iff_differentiableOn.mp hol).const_mul _
  let f := fun z : ℂ => Complex.exp ((p:ℂ) * w z)
  have fr (x : ℝ) : f x = (Real.exp (p*r x) : ℂ) := by
    unfold f
    rw [wr, Complex.ofReal_exp, Complex.ofReal_mul]
  have pos (z : ℂ) (hz : z ∈ Strip H) : 0 < (f z).re := by
    rw [show f z = _ from rfl, Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    apply abs_lt.mp
    have h : |(v z).im| < H / 2 := into hz
    have e : |((p:ℂ)*w z).im| = p * |(v z).im| := by
      rcases sign with rfl | rfl <;> simp [w, abs_mul, abs_of_pos hp]
    rw [e]
    linarith [mul_lt_mul_of_pos_left h hp]
  have bound (x u : ℝ) (hu : 0 < u) : r (x + u) ≤ r x + u := by
    apply real_bound hp
    have est := cayley_estimate hp ep f pos (dw.const_mul _ |>.cexp) x u hu
    rwa [← Complex.ofReal_add, fr, fr] at est
  have one : r 1 = r 0 + 1 := by
    have e := per 0 (by simpa using Strip.real hH 0)
    rw [zero_add] at e
    rcases sign with rfl | rfl <;> simp [r,w,e,add_comm]
  have eq (u : ℝ) (hu : 0 < u) (h : u < 1) : r u = u + r 0 := by
    have e := bound u (1-u) (by linarith)
    have d := bound 0 u hu
    rw [add_sub_cancel, one] at e
    rw [zero_add] at d
    linarith
  have eq' : EqOn w (fun z => z + (r 0:ℂ)) (Strip H) := by
    refine (dw.analyticOnNhd (Strip.isOpen H)).eqOn_of_preconnected_of_frequently_eq
      (fun z _ => analyticAt_id.add analyticAt_const) (Strip.convex H).isPreconnected
      (Strip.real hH 0) ?_
    have t : Filter.Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] ((0:ℝ):ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact fun e => (show 0 < y from hy).ne' (Complex.ofReal_injective e)
    apply t.frequently
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with y hy h
    rw [wr, eq _ hy h, Complex.ofReal_add]
  refine ⟨r 0,fun z hz => ?_⟩
  have e := eq' hz
  change (k:ℂ)*v z = z + (r 0:ℂ) at e
  rw [← e]
  rcases sign with rfl | rfl <;> simp

end StripEstimate

/-- Transport a free homotopy to the two cyclic covering strips. The
height comparison in both directions gives equality. The resulting
strip rigidity forces the real axes to correspond. -/
theorem unique_of_strip (hx : T2Space X) (mx : IsManifold 𝓘(ℂ) ω X)
    (a b : ClosedGeodesic C) (same : ClassImage id a b) :
    a.trace = b.trace := by
  let := mx
  have cmp (g h : ClosedGeodesic C) (free : ClassImage id g h)
      {H K : ℝ} (A : StripCover X H) (B : StripCover X K)
      (core : ∀ x : ℝ, A.p x = g.path (g.length * x))
      (core' : ∀ x : ℝ, B.p x = h.path (h.length * x)) :
      K ≤ H ∧ (K = H → h.trace ⊆ g.trace) := by
    obtain ⟨k,sign,β,line,step⟩ := A.lift_core core free
    obtain ⟨v,into,proj,rule,hol⟩ := A.lift_strip B.pos B.p B.holomorphic
      (fun z hz => by simpa using B.period z hz 1) β
      (fun s => (line s).trans (core' s).symm) step
    obtain ⟨le,real⟩ := StripEstimate.compare B.pos A.pos v into hol k sign rule
    refine ⟨le, ?_⟩
    rintro he _ ⟨t,rfl⟩
    let x := t / h.length
    have eq : ((v x).re : ℂ) = v x := by
      simpa [real he x] using Complex.re_add_im (v x)
    refine ⟨g.length * (v x).re,?_⟩
    rw [← core, eq, proj _ (Strip.real B.pos x), core', show h.length * x = t from
      mul_div_cancel₀ _ h.pos.ne']
  obtain ⟨H,A,_,core⟩ := External.cyclic_strip hx mx a
  obtain ⟨K,B,_,core'⟩ := External.cyclic_strip hx mx b
  obtain ⟨le,h⟩ := cmp a b same A B core core'
  obtain ⟨ge,g⟩ := cmp b a same.reverse B A core' core
  exact Subset.antisymm (g (le_antisymm ge le)) (h (le_antisymm le ge))

end

section
omit hX hY mX mY
open Filter Topology
/-- Any strip covering of a hyperbolic surface is surjective. The
given half-plane covering shows path connectedness of the target. -/
theorem Collar.StripCover.surjective {H : ℝ} (A : StripCover X H) (C : Cover X) :
    Function.Surjective ((Strip H).domRestrict A.p) := by
  exact Collar.strip_surjective C A.pos A.covering

/-- An equal-height lift with winding ±1 yields a homeomorphism
between the two universal covering strips. -/
theorem StripEstimate.homeo {H : ℝ} (hH : 0 < H)
    (v : ℂ → ℂ) (into : MapsTo v (Strip H) (Strip H))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v (Strip H))
    (k : ℤ) (sign : k = 1 ∨ k = -1) (per : ∀ z ∈ Strip H, v (z + 1) = v z + k) :
    ∃ T : Strip H ≃ₜ Strip H, ∀ z : Strip H, (T z).val = v z := by
  obtain ⟨c,eq⟩ := StripEstimate.affine hH v into hol k sign per
  let f : Strip H → Strip H := fun z => ⟨(k:ℂ) * (z.val + c), eq _ z.property ▸ into z.property⟩
  let g : Strip H → Strip H := fun z => ⟨(k:ℂ) * z.val - c, by
    rcases sign with rfl | rfl <;> simpa [Strip] using z.property⟩
  have gf : Function.LeftInverse g f := by
    intro z
    apply Subtype.ext
    rcases sign with rfl | rfl <;> simp [f,g]
  have fg : Function.RightInverse g f := by
    intro z
    apply Subtype.ext
    rcases sign with rfl | rfl <;> simp [f,g]
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  exact ⟨⟨⟨f,g,gf,fg⟩,cf,cg⟩,fun z => (eq _ z.property).symm⟩

/-- The strip comparison proves Schwarz–Pick for free homotopy classes.
Equality makes the induced map between universal covers an isomorphism,
so the original map is a surjective covering. -/
theorem schwarz_via_strips
    (hx : T2Space X) (hy : T2Space Y)
    (mx : IsManifold 𝓘(ℂ) ω X) (my : IsManifold 𝓘(ℂ) ω Y)
    (f : Y → X) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (g : ClosedGeodesic C) (h : ClosedGeodesic D) (same : ClassImage f g h) :
    g.length ≤ h.length ∧
      (g.length = h.length → Function.Surjective f ∧ IsCoveringMap f) := by
  let := my
  obtain ⟨H,A,ag,core⟩ := External.cyclic_strip hx mx g
  obtain ⟨K,B,bh,core'⟩ := External.cyclic_strip hy my h
  obtain ⟨k,sign,β,line,step⟩ := A.lift_core core same
  obtain ⟨v,into,proj,rule,dh⟩ := A.lift_strip B.pos (f ∘ B.p)
    (hol.comp_mdifferentiableOn B.holomorphic)
    (fun z hz => congrArg f (by simpa using B.period z hz 1)) β
    (fun s => (line s).trans (congrArg f (core' s).symm)) step
  have le := (StripEstimate.compare B.pos A.pos v into dh k sign rule).1
  constructor
  · apply (mul_le_mul_iff_left₀ B.pos).mp
    have t := mul_le_mul_of_nonneg_left le g.pos.le
    linarith
  intro e
  have kh : K = H := by
    rw [e] at ag
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero h.pos.ne') (bh.trans ag.symm)
  subst K
  obtain ⟨T, ht⟩ := StripEstimate.homeo A.pos v into dh k sign rule
  let p := ((Strip H).domRestrict A.p) ∘ T
  have comm (x : Strip H) : f (B.p x) = p x := by
    change _ = A.p (T x)
    rw [ht]
    exact (proj _ x.property).symm
  have onto : Function.Surjective p := (A.surjective C).comp T.surjective
  let := (Strip.convex H).contractibleSpace ⟨_,Strip.real A.pos 0⟩
  let := (Strip.isOpen H).locallyPathConnectedSpace
  refine ⟨?_, Cyclic.descend (r := f) (A.covering.comp_homeomorph T) B.covering onto
    (B.surjective D) comm⟩
  intro y
  obtain ⟨z,rfl⟩ := onto y
  exact ⟨_, comm z⟩

end

namespace External

omit hX hY mX mY in
/-- Schwarz–Pick on free homotopy classes for an arbitrary holomorphic
map. Attaining equality forces the map to be a covering. -/
theorem schwarz_class (_ : T2Space X) (_ : T2Space Y)
    (_ : IsManifold 𝓘(ℂ) ω X) (_ : IsManifold 𝓘(ℂ) ω Y)
    (f : Y → X) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (g : ClosedGeodesic C) (h : ClosedGeodesic D) (same : ClassImage f g h) :
    g.length ≤ h.length ∧
      (g.length = h.length → Function.Surjective f ∧ IsCoveringMap f) := by
  rename_i hx hy mx my
  exact schwarz_via_strips hx hy mx my f hol g h same

end External

namespace External

omit hX mX in
/-- Hyperbolic geometry. Closed geodesics in the same unoriented free
homotopy class have the same image. No simplicity assumption is needed. -/
theorem geodesic_unique (_ : T2Space X) (_ : IsManifold 𝓘(ℂ) ω X)
    {C : Cover X} (a b : ClosedGeodesic C) (same : ClassImage id a b) :
    a.trace = b.trace := by
  rename_i hx mx
  exact unique_of_strip hx mx a b same

end External

namespace External

omit hX mX hY mY in
/-- Lift each annulus separately. If two lifts met modulo ℤ, projecting
the common point would put it in two disjoint annuli. Grötzsch upstairs
then gives the desired bound at exactly the cyclic strip height. -/
theorem cyclic_packing (_ : T2Space X) (_ : T2Space Y)
    (_ : IsManifold 𝓘(ℂ) ω X) (_ : IsManifold 𝓘(ℂ) ω Y)
    (j : Filling Y P) (g : ClosedGeodesic C) {n : ℕ} (a : Fin n → ClosedGeodesic D)
    (U : Fin n → Set Y) (m : Fin n → ℝ)
    (same : ∀ i, j.SameClass g (a i)) (ann : ∀ i, AnnulusInClass (a i) (U i) (m i))
    (disj : ∀ i k, i ≠ k → Disjoint (U i) (U k)) :
    (∑ i, m i) ≤ Real.pi / (2 * g.length) := by
  rename_i hx hy mx my
  obtain ⟨H, A, scale, core⟩ := cyclic_strip hx mx g
  have existsLift (i : Fin n) :
      ∃ v : ℂ → ℂ, EssentialStrip (m i) H v ∧
        ∀ z ∈ Strip (m i), A.p (v z) ∈ j.incl '' U i := by
    apply A.lift_annulus core j (a i) (same i)
    rcases ann i with ⟨hc, hm⟩ | chart
    · rw [hm]
      exact collar_coordinate hy my (a i) (U i) hc
    · exact chart
  choose v data using existsLift
  have sep (i k : Fin n) (ne : i ≠ k) (z : ℂ) (hz : z ∈ Strip (m i))
      (w : ℂ) (hw : w ∈ Strip (m k)) (b : ℤ) : v i z ≠ v k w + b := by
    intro eq
    have ep := (congrArg A.p eq).trans (A.period _ ((data k).1.into hw) b)
    have dz := (data i).2 _ hz
    rw [ep] at dz
    exact disjoint_left.mp (disjoint_image_of_injective j.embedding.injective (disj i k ne))
      dz ((data k).2 _ hw)
  apply (groetzsch A.pos m v (fun i => (data i).1) sep).trans_eq
  exact (eq_div_iff (mul_pos (by norm_num) g.pos).ne').mpr ((mul_comm _ _).trans scale)

end External

namespace Collar

omit hX mX in
theorem Selection.parallel {j : Filling Y P} {g : ClosedGeodesic C}
    {L : ℝ} (small : L < shortLimit) {t : Finset (ClosedGeodesic D)}
    (ht : Selection j g L t) : Parallel j g t := by
  have short (h : ClosedGeodesic D) (hh : h ∈ t) := (ht.short h hh).trans small
  refine ⟨?_, ht.same, ?_⟩
  · intro h hh
    apply h.simple_of_noCrossing
    intro cross
    linarith [HyperbolicSurface.self_crossing_bound Y D h cross, short h hh, shortLimit_pos]
  · intro h hh k hk ne
    exact (short_separation Y D h k (short h hh) (short k hk)).resolve_left
      (fun eq => ne (ht.distinct hh hk eq))

omit hX mX in
/-- Complete a prescribed finite selection without changing any of its
chosen parametrizations. This lets the lower estimate use actual members
of the collar subdivision, even when several lengths coincide. -/
theorem Selection.extend {j : Filling Y P} {g : ClosedGeodesic C}
    {L : ℝ} (small : L < shortLimit) {t : Finset (ClosedGeodesic D)}
    (ht : Selection j g L t)
    {N : ℕ} (cap : ∀ u : Finset (ClosedGeodesic D), Parallel j g u → u.card ≤ N + 1) :
    ∃ (s : ℕ) (a : Fin s → ClosedGeodesic D), ShortList j g L a ∧
      s ≤ N + 1 ∧ (∑ h ∈ t, 1 / h.length) ≤ ∑ i, 1 / (a i).length := by
  classical
  let sizes : Set ℕ := {n | ∃ u : Finset (ClosedGeodesic D), t ⊆ u ∧
    Selection j g L u ∧ u.card = n}
  have bounded : sizes ⊆ Iic (N + 1) := by
    rintro _ ⟨u, _, hu, rfl⟩
    exact cap u (hu.parallel small)
  obtain ⟨_, ⟨u, sub, hu, rfl⟩, maximal⟩ :=
    ((Set.finite_Iic _).subset bounded).exists_maximalFor id _ ⟨_, t, le_rfl, ht, rfl⟩
  let e : Fin u.card ≃ ↥u := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
  let a := fun i => (e i).val
  refine ⟨u.card, a, ⟨fun i => hu.short _ (e i).property, fun i => hu.same _ (e i).property,
    ?_, ?_⟩, cap u (hu.parallel small), ?_⟩
  · intro i k eq
    exact e.injective (Subtype.ext (hu.distinct (e i).property (e k).property eq))
  · intro h hh same
    by_contra missing
    have absent : h.trace ∉ ClosedGeodesic.trace '' (u : Set (ClosedGeodesic D)) := by
      rintro ⟨k, hk, eq⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨k, hk⟩
      apply missing
      exact ⟨i, by unfold a; rw [hi]; exact eq.symm⟩
    have fresh : h ∉ u := fun hm => absent ⟨h, hm, rfl⟩
    have bigger : Selection j g L (insert h u) := by
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hku
        · exact hh
        · exact hu.short _ hku
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hku
        · exact same
        · exact hu.same _ hku
      · rw [Finset.coe_insert]
        exact (Set.injOn_insert (show h ∉ (u : Set (ClosedGeodesic D)) from fresh)).mpr
          ⟨hu.distinct, absent⟩
    have next : u.card + 1 ∈ sizes :=
      ⟨insert h u, sub.trans (Finset.subset_insert h u), bigger, Finset.card_insert_of_notMem fresh⟩
    exact Nat.not_succ_le_self _ (maximal next (Nat.le_succ _))
  · calc
      _ ≤ ∑ h ∈ u, 1 / h.length :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun h _ _ => (one_div_pos.mpr h.pos).le)
      _ = ∑ h : ↥u, 1 / h.val.length :=
        (Finset.sum_coe_sort u (fun h => 1 / h.length)).symm
      _ = _ := (e.sum_comp (fun h => 1 / h.val.length)).symm

/-- A single embedded annulus cannot have modulus greater than that of
its cyclic cover. Take the identity filling with no deleted points. -/
theorem AnnulusInClass.le_cyclic {g : ClosedGeodesic C} {U : Set X} {m : ℝ}
    (a : AnnulusInClass g U m) : m ≤ Real.pi / (2 * g.length) := by
  have h := External.cyclic_packing hX hX mX mX (Filling.identity X) g
    (fun _ : Fin 1 => g) (fun _ => U) (fun _ => m)
    (fun _ => Filling.same_self g) (fun _ => a)
    (fun i k ne => (ne (Subsingleton.elim i k)).elim)
  simpa using h

/-- The length errors are converted from modulus units using curvature −4. -/
theorem modulus_scale (l : ℝ) :
    Real.pi / (2 * l) = Real.pi / 2 * (1 / l) := by ring

/-- Simultaneous collars for short traces give the upper bound. Treat the
empty family separately, since the sum of the empty set is never strict. -/
theorem ShortList.upper {j : Filling Y P} {g : ClosedGeodesic C} {L : ℝ}
    (small : L < shortLimit) {s : ℕ} {a : Fin s → ClosedGeodesic D}
    (ha : ShortList j g L a) (count : s ≤ P.card + 1) :
    (∑ i, 1 / (a i).length) < 1 / g.length + 2 * ((P.card : ℝ) + 1) / Real.pi := by
  have short (i : Fin s) := (ha.short i).trans small
  have simple (i : Fin s) : (a i).Simple := by
    apply (a i).simple_of_noCrossing
    intro cross
    linarith [HyperbolicSurface.self_crossing_bound Y D (a i) cross, short i, shortLimit_pos]
  have disjoint (i k : Fin s) (ne : i ≠ k) : Disjoint (a i).trace (a k).trace :=
    (short_separation Y D (a i) (a k) (short i) (short k)).resolve_left
      (fun eq => ne (ha.distinct eq))
  obtain ⟨U, collars, sep⟩ := HyperbolicSurface.theorem_6_3 a simple disjoint
  have pack := External.cyclic_packing hX hY mX mY j g a U
    (fun i => collarModulus (a i).length) ha.same
    (fun i => Or.inl ⟨collars i, rfl⟩) sep
  rcases s.eq_zero_or_pos with rfl | pos
  · rw [Finset.sum_of_isEmpty]
    have := g.pos
    positivity
  have : Nonempty (Fin s) := ⟨⟨0, pos⟩⟩
  have est : (∑ i, (Real.pi / 2 * (1 / (a i).length) - 1)) <
      Real.pi / (2 * g.length) := by
    refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_) pack
    intro i _
    rw [← modulus_scale]
    exact (proposition_6_1_c (a i).pos).1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_fin, modulus_scale] at est
  have size : (s : ℝ) ≤ P.card + (1 : ℝ) := by exact_mod_cast count
  apply (mul_lt_mul_iff_right₀ (show 0 < Real.pi / 2 by positivity)).mp
  rw [mul_add, show Real.pi / 2 * (2 * ((P.card : ℝ) + 1) / Real.pi) =
    (P.card : ℝ) + 1 by field_simp]
  linarith

end Collar

include hX hY mX mY

/-- A genuine filling omits a point, ruling out equality in Schwarz–Pick.
This has no simplicity or shortness restriction. -/
theorem filling_strict (j : Filling Y P) (hp : 0 < P.card)
    (g : ClosedGeodesic C) (h : ClosedGeodesic D) (same : j.SameClass g h) :
    g.length < h.length := by
  obtain ⟨le, rigid⟩ := External.schwarz_class hX hY mX mY
    j.incl j.holomorphic g h same
  apply le.lt_of_ne
  intro eq
  obtain ⟨p, hp'⟩ := Finset.card_pos.mp hp
  have hit : p ∈ range j.incl := (rigid eq).1 p
  rw [j.image] at hit
  exact hit hp'

end Surface
end
