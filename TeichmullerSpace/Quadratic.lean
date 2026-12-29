/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.StandardSphere

@[expose] public section
/-! # Quadratic polynomials on the oriented topological sphere -/
open Surface Filter Topology Set Polynomial
open scoped OnePoint
namespace Thurston.Quadratic
open Sphere
open scoped Thurston.Sphere
noncomputable section

def shift (c : ℂ) : Y ≃ₜ Y := (Homeomorph.addRight c).onePointCongr
def square : Y → Y := OnePoint.map (fun z : ℂ => z ^ 2)
def poly (c : ℂ) : Y → Y := shift c ∘ square

@[simp] theorem poly_infty (c : ℂ) : poly c ∞ = ∞ := rfl
@[simp] theorem poly_coe (c z : ℂ) : poly c (z : Y) = ((z ^ 2 + c : ℂ) : Y) := rfl

theorem cont (c : ℂ) : Continuous (poly c) := by
  apply (shift c).continuous.comp
  apply OnePoint.continuous_map (continuous_id.pow 2)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact tendsto_pow_cobounded_cobounded (by decide : (2 : ℕ) ≠ 0)

theorem rational (c : ℂ) : RationalOnSphere (poly c) := by
  refine ⟨cont c, X^2 + C c, 1, one_ne_zero, isCoprime_one_right, ?_⟩
  intro z
  simp

theorem positive_shift (c : ℂ) : PositiveMarking (shift c) := by
  let b := (shift c).toOpenPartialHomeomorph.trans south
  change OrientedChart b
  apply (orientedChart_iff _).mpr
  intro a ha x hx bx
  have sx : x ∈ south.source := by
    rw [south_source]
    exact fun e => (show shift c x ≠ ∞ from by have h : shift c x ∈ south.source := bx.2; rwa [south_source] at h)
      (congrArg (shift c) e)
  have h := (orientedChart_iff _).mp (oriented (show south ∈ atlas ℂ Y from Or.inl rfl))
    a ha x hx sx
  have he (y : Y) (hy : y ∈ south.source) : b y = south y + c := by
    rw [south_source] at hy
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
    change south ((z + c : ℂ) : Y) = south (z : Y) + c
    rw [south_coe, south_coe]
  obtain ⟨L, ht⟩ := h
  refine ⟨L, ?_⟩
  filter_upwards [ht, nhdsWithin_le_nhds (south.open_source.mem_nhds sx)] with y hy my
  exact ⟨hy.1, by rw [he y my, he x sx, add_sub_add_right_eq_sub, hy.2]⟩

open scoped Classical
def multiplicity (x : Y) : ℕ :=
  if x = ∞ ∨ x = ((0 : ℂ) : Y) then 2 else 1

@[simp] theorem mult_fin (z : ℂ) : multiplicity (z : Y) = if z = 0 then 2 else 1 := by
  simp [multiplicity]

/-- Away from 0, squaring itself is a positive local coordinate. -/
theorem squareChart (z : ℂ) (hz : z ≠ 0) :
    ∃ a : OpenPartialHomeomorph Y ℂ, OrientedChart a ∧ (z : Y) ∈ a.source ∧
      ∀ w : ℂ, a (w : Y) = w ^ 2 := by
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa [Pi.pow_def] using (hasStrictDerivAt_id z).pow 2
  have ht := hd.hasStrictFDerivAt_equiv (mul_ne_zero two_ne_zero hz)
  let e := ht.toOpenPartialHomeomorph _
  let U := ({((0 : ℂ) : Y)} : Set Y)ᶜ
  let a := (south.trans e).restrOpen U isClosed_singleton.isOpen_compl
  have hx : (z : Y) ∈ a.source := by
    have hs : (z : Y) ∈ south.source := by rw [south_source]; exact OnePoint.coe_ne_infty _
    exact ⟨⟨hs, show south (z : Y) ∈ e.source by rw [south_coe]; exact ht.mem_toOpenPartialHomeomorph_source⟩,
      fun h => hz (OnePoint.coe_injective h)⟩
  refine ⟨a, ?_, hx, fun w => by change south (w : Y) ^ 2 = _; rw [south_coe]⟩
  apply (orientedChart_iff _).mpr
  intro k hk x kx ax
  have sx : x ∈ south.source := ax.1.1
  have nz : south x ≠ 0 := fun h => ax.2
    ((south.left_inv sx).symm.trans (congrArg OnePoint.some h))
  apply ((orientedChart_iff _).mp (oriented (show south ∈ atlas ℂ Y from Or.inl rfl)) k hk x kx sx).trans
  apply SameOrientation.mul (d := fun y => south y + south x)
  · filter_upwards [south.open_source.mem_nhds sx] with y hy
    exact (south.continuousAt hy).add continuousAt_const
  · rw [← two_mul]; exact mul_ne_zero two_ne_zero nz
  · exact Eventually.of_forall fun y => by
      change (south y)^2 - (south x)^2 = _
      ring

theorem model (c : ℂ) (x : Y) : PowerModel (poly c) x (multiplicity x) := by
  have ns : OrientedChart north := oriented (show north ∈ atlas ℂ Y from Or.inr rfl)
  have ss : OrientedChart south := oriented (show south ∈ atlas ℂ Y from Or.inl rfl)
  induction x using OnePoint.rec with
  | infty =>
    let b := (shift (-c)).toOpenPartialHomeomorph.trans north
    have hb := (marking_iff _).mp (positive_shift (-c)).oriented north (Or.inr rfl)
    have nx : (∞ : Y) ∈ north.source := OnePoint.infty_ne_coe _
    have bx : poly c ∞ ∈ b.source := ⟨trivial, nx⟩
    rw [show multiplicity ∞ = 2 by simp [multiplicity]]
    refine ⟨by decide, north, b, ns, hb, nx, bx, rfl, rfl, ?_⟩
    filter_upwards [north.open_source.mem_nhds nx,
      (cont c).continuousAt.tendsto (b.open_source.mem_nhds bx)] with y hy by'
    refine ⟨hy, by', ?_⟩
    induction y using OnePoint.rec with
    | infty => exact (zero_pow (by decide : (2 : ℕ) ≠ 0)).symm
    | coe w =>
      change (w ^ 2 + c + -c)⁻¹ = (w⁻¹)^2
      rw [add_neg_cancel_right, inv_pow]
  | coe z =>
    have hp : poly c (z : Y) ∈ south.source := by
      rw [poly_coe, south_source]; exact OnePoint.coe_ne_infty _
    have sz : (z : Y) ∈ south.source := by rw [south_source]; exact OnePoint.coe_ne_infty _
    let b := south.trans (Homeomorph.addRight (-(z^2 + c))).toOpenPartialHomeomorph
    have bx : poly c (z : Y) ∈ b.source := ⟨hp, trivial⟩
    have be (w : ℂ) : b (poly c (w : Y)) = w ^ 2 - z ^ 2 := by
      change south ((w ^ 2 + c : ℂ) : Y) + -(z ^ 2 + c) = _
      rw [south_coe, ← sub_eq_add_neg, add_sub_add_right_eq_sub]
    have bz : b (poly c (z : Y)) = 0 := (be z).trans (sub_self _)
    rw [mult_fin]
    by_cases hz : z = 0
    · subst z
      rw [ite_eq_left rfl]
      refine ⟨by decide, south, b, ss, oriented_translate south ss _, sz, bx, south_coe _, bz, ?_⟩
      filter_upwards [south.open_source.mem_nhds sz,
        (cont c).continuousAt.tendsto (b.open_source.mem_nhds bx)] with y hy hy'
      refine ⟨hy, hy', ?_⟩
      rw [south_source] at hy
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
      rw [be, south_coe]; simp
    rw [ite_eq_right hz]
    obtain ⟨a, ha, ax, he⟩ := squareChart z hz
    let j := a.trans (Homeomorph.addRight (-(z^2))).toOpenPartialHomeomorph
    have je (w : ℂ) : j (w : Y) = w^2 - z^2 := congrArg (· + -(z^2)) (he w)
    refine ⟨by decide, j, b, oriented_translate a ha _, oriented_translate south ss _,
      ⟨ax, trivial⟩, bx, (je z).trans (sub_self _), bz, ?_⟩
    filter_upwards [south.open_source.mem_nhds sz, a.open_source.mem_nhds ax,
      (cont c).continuousAt.tendsto (b.open_source.mem_nhds bx)] with y hy ay by'
    refine ⟨⟨ay, trivial⟩, by', ?_⟩
    rw [south_source] at hy
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
    rw [be, je, pow_one]

theorem fiber_infty (c : ℂ) : poly c ⁻¹' {∞} = {∞} := by
  ext y
  induction y using OnePoint.rec with
  | infty => simp
  | coe z => simp

theorem fiber_at (c z : ℂ) :
    poly c ⁻¹' {poly c (z : Y)} = {(z : Y), ((-z : ℂ) : Y)} := by
  ext y
  induction y using OnePoint.rec with
  | infty => simp
  | coe w => simp [sq_eq_sq_iff_eq_or_eq_neg]

theorem has_root (c w : ℂ) : ∃ z : ℂ, poly c ↑z = (w : Y) := by
  obtain ⟨z, h⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) (show 0 < 2 by decide)
  exact ⟨z, by rw [poly_coe, h, sub_add_cancel]⟩

theorem finite (c : ℂ) (y : Y) : (poly c ⁻¹' {y}).Finite := by
  induction y using OnePoint.rec with
  | infty => rw [fiber_infty]; exact finite_singleton _
  | coe w =>
    obtain ⟨z, eq⟩ := has_root c w
    rw [← eq, fiber_at]
    exact (finite_singleton _).insert _

theorem degree (c : ℂ) (y : Y) : ∑ x ∈ (finite c y).toFinset, multiplicity x = 2 := by
  induction y using OnePoint.rec with
  | infty =>
    have eq : (finite c ∞).toFinset = {∞} := by ext x; rw [Set.Finite.mem_toFinset, fiber_infty]; simp
    rw [eq, Finset.sum_singleton]
    simp [multiplicity]
  | coe w =>
    obtain ⟨z, e⟩ := has_root c w
    have eq : (finite c ↑w).toFinset = {(z : Y), ((-z : ℂ) : Y)} := by
      ext x
      rw [Set.Finite.mem_toFinset, ← e, fiber_at]
      simp
    rw [eq]
    by_cases hz : z = 0
    · subst z; simp
    have hne : z ≠ -z := by
      intro hh
      exact mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) hz (by rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact hh)
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    simp [hz]

/-- A quadratic polynomial with a supplied proof of postcritical finiteness. -/
def ofPCF (c : ℂ) (h : (postcritical (poly c) multiplicity).Finite) : ThurstonMap Y where
  sphere := ⟨Homeomorph.refl _⟩
  f := poly c
  continuous := cont c
  localDegree := multiplicity
  model := model c
  degree := 2
  degree_ge_two := le_rfl
  fiber_finite := finite c
  degree_formula := degree c
  pcf := h

theorem realizes (c : ℂ) (h : (postcritical (poly c) multiplicity).Finite) :
    Realizes (ofPCF c h) (poly c) :=
  ⟨Homeomorph.refl _, Homeomorph.refl _, positiveId, positiveId, rational c,
    ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => (Homeomorph.refl _).isHomeomorph⟩, fun _ => rfl⟩

theorem fixed (c : ℂ) (h : (postcritical (poly c) multiplicity).Finite) :
    Function.IsFixedPt (ofPCF c h).sigma (basepoint (ofPCF c h).P) :=
  fixed_basepoint _ (rational c).mdifferentiable

end
end Thurston.Quadratic
