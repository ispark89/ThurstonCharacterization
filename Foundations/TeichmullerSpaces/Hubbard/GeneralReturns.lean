/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FiniteIntervals
public import Foundations.RiemannSurfaces.Flat.Transversal

/-! Almost-everywhere first return from arbitrary regular bounded
transversals, without a closed-leaf hypothesis. -/
@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard

variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

omit [T2Space X] in
/-- Rotate a vertical development of -q to a horizontal development of q. -/
theorem rotate_development {D : Set ℂ} {f : ℂ → X} (op : IsOpen D)
    (nat : NaturalDevelopment (opposite q) D f) :
    NaturalDevelopment q ((fun z : ℂ => I*z) ⁻¹' D) (f ∘ fun z => I*z) := by
  let τ := fun z : ℂ => I*z
  have d (z : ℂ) : HasDerivAt τ I z := by
    simpa [τ] using (hasDerivAt_id' z).const_mul I
  refine ⟨?_,fun z hz => nat.avoids _ hz,?_⟩
  · intro z hz
    exact ((nat.hol.mdifferentiableAt (op.mem_nhds hz)).comp z
      (d z).differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  · intro z hz e he
    have a := analyticAt_chart_comp op nat.hol hz e he
    have ch := (a.differentiableAt.hasDerivAt.comp z (d z)).deriv
    change deriv (e.val ∘ (f ∘ τ)) z = _ at ch
    have u := nat.unit (τ z) hz e he
    change (-q.coeff e (e.val (f (τ z)))) * deriv (e.val ∘ f) (τ z)^2 = 1 at u
    change q.coeff e (e.val (f (τ z))) * deriv (e.val ∘ (f ∘ τ)) z^2 = 1
    rw [ch,mul_pow,I_sq,← mul_assoc,mul_neg_one,← neg_mul]
    exact u

theorem rotate_xy (t y : ℝ) : I*xy t y = verticalPoint (-y) t := by
  simp only [xy,verticalPoint,ofReal_neg]
  rw [mul_add,← mul_assoc,mul_comm I (y:ℂ),mul_assoc,← pow_two,I_sq]
  ring

def horizontalDomain (A : Transversal (opposite q)) : Set ℂ :=
    (fun z : ℂ => I*z) ⁻¹' sectionDomain (opposite q) A

def horizontalDevelopment (A : Transversal (opposite q)) : ℂ → X :=
    sectionDevelopment (opposite q) A ∘ fun z => I*z

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem horizontalDomain_open (A : Transversal (opposite q)) : IsOpen (horizontalDomain A) :=
  (sectionDomain_open (opposite q) A).preimage (continuous_const.mul continuous_id)

theorem horizontalDevelopment_natural (A : Transversal (opposite q)) :
    NaturalDevelopment q (horizontalDomain A) (horizontalDevelopment A) :=
  rotate_development (sectionDomain_open (opposite q) A) (sectionDevelopment_natural (opposite q) A)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem horizontal_domain_at (A : Transversal (opposite q)) (t y : ℝ) :
    xy t y ∈ horizontalDomain A ↔ verticalPoint (-y) t ∈ sectionDomain (opposite q) A := by
  change I*xy t y ∈ sectionDomain (opposite q) A ↔ _
  rw [rotate_xy]

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem horizontal_at (A : Transversal (opposite q)) (t y : ℝ) :
    horizontalDevelopment A (xy t y) = sectionDevelopment (opposite q) A (verticalPoint (-y) t) := by
  unfold horizontalDevelopment
  rw [Function.comp_apply,rotate_xy]

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- A hit on a closed transverse section at any positive regular time
gives a least positive hit. The initial germ prevents arbitrarily early
returns. -/
theorem first_return_of_hit {D : Set ℂ} {f : ℂ → X}
    (nat : NaturalDevelopment q D f) (cl : IsClosed J) {y b : ℝ}
    (bp : 0 < b) (seg : ∀ t ∈ Icc 0 b, xy t y ∈ D)
    (start : f (xy 0 y) ∈ J)
    (tr : ∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J → z.re = 0)
    (hit : f (xy b y) ∈ J) : ∃ T, FirstReturn D f J y T := by
  let z := fun t : ℝ => xy t y
  have ct : Continuous z := by unfold z xy; fun_prop
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), f (z t) ∈ J → t = 0 := by
    filter_upwards [ct.continuousAt.eventually tr] with t ht h
    simpa [z,xy] using ht h
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp near
  have gap (t : ℝ) (tp : 0 < t) (h : f (z t) ∈ J) : r ≤ t := by
    by_contra! lt
    exact tp.ne' (ball (y := t) (by simpa [Real.dist_eq,abs_of_pos tp] using lt) h)
  let E := Icc r b ∩ (f ∘ z) ⁻¹' J
  have co : ContinuousOn (f ∘ z) (Icc r b) :=
    nat.hol.continuousOn.comp ct.continuousOn (fun t ht => seg t ⟨rp.le.trans ht.1,ht.2⟩)
  have cmp := isCompact_Icc.of_isClosed_subset (co.preimage_isClosed_of_isClosed isClosed_Icc cl)
    (show E ⊆ Icc r b from inter_subset_left)
  obtain ⟨T,mem,least⟩ := cmp.exists_isLeast ⟨b,⟨gap b bp hit,le_rfl⟩,hit⟩
  refine ⟨T,rp.trans_le mem.1.1,fun t ht => seg t ⟨ht.1,ht.2.trans mem.1.2⟩,start,mem.2,?_⟩
  intro t ht bad
  exact ht.2.not_ge (least (show t ∈ E from ⟨⟨gap t ht.1 bad,ht.2.le.trans mem.1.2⟩,bad⟩))

variable [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Almost every starting point of the transversal has a genuine finite
first return. The finite singular exceptions are proved by the prong
count, and infinite nonreturning rays by the area-packing argument. -/
theorem ae_first_return_general (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (a : q.area univ = 1) (A : Transversal (opposite q)) {H : ℝ}
    (bound : ∀ y ∈ Ioo 0 H, -y ∈ Ioo A.l A.r)
    (cl : IsClosed J)
    (start : ∀ y ∈ Ioo 0 H, horizontalDevelopment A (xy 0 y) ∈ J)
    (inj : InjOn (fun y => horizontalDevelopment A (xy 0 y)) (Ioo 0 H))
    (tr : ∀ y ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 y), horizontalDevelopment A z ∈ J → z.re = 0) :
    ∀ᵐ y ∂volume.restrict (Ioo 0 H),
      ∃ T, FirstReturn (horizontalDomain A) (horizontalDevelopment A) J y T := by
  let D := horizontalDomain A
  let f := horizontalDevelopment A
  have op := horizontalDomain_open A
  have nat := horizontalDevelopment_natural A
  have nz := coefficient_nonzero_of_area (q := opposite q) ((opposite_area q univ).trans a)
  let B : Set ℝ := {x ∈ Ioo (-H) 0 | ∃ p ∈ singularSet (opposite q),
    Nonempty (CriticalDeparture (sectionDomain (opposite q) A)
      (sectionDevelopment (opposite q) A) J x p)}
  have vi : InjOn (fun x => sectionDevelopment (opposite q) A (verticalPoint x 0)) (Ioo (-H) 0) := by
    intro x hx z hz eq
    have nx : -x ∈ Ioo 0 H := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have nz' : -z ∈ Ioo 0 H := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have e : f (xy 0 (-x)) = f (xy 0 (-z)) := by simpa [f,horizontal_at] using eq
    exact neg_injective (inj nx nz' e)
  have fin : B.Finite := finite_all_critical_departures nz
    (sectionDomain_open (opposite q) A) (sectionDevelopment_natural (opposite q) A) vi
  have outside : ∀ᵐ y ∂volume, y ∉ Neg.neg '' B := by
    apply ae_iff.mpr
    rw [show {y | ¬y ∉ Neg.neg '' B} = Neg.neg '' B by ext y; simp]
    exact (fin.image Neg.neg).countable.measure_zero volume
  have initial (y : ℝ) (hy : y ∈ Ioo 0 H) : xy 0 y ∈ D := by
    apply (horizontal_domain_at A 0 y).mpr
    simpa [verticalPoint] using (transversal_initial (opposite q) A (-y) (bound y hy)).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae outside,
    ae_return_of_continuation C op nat cl initial start inj] with y hy out ret
  rcases section_continuation_dichotomy nz A (bound y hy) with full|⟨T,tp,p,ps,seg,lim⟩
  · obtain ⟨b,bp,hb⟩ := ret (fun t ht => (horizontal_domain_at A t y).mpr (full t ht.le))
    exact first_return_of_hit nat cl bp (fun t ht => (horizontal_domain_at A t y).mpr (full t ht.1))
      (start y hy) (tr y hy) hb
  · by_cases ex : ∃ b ∈ Ioo 0 T, f (xy b y) ∈ J
    · obtain ⟨b,hb,hit⟩ := ex
      exact first_return_of_hit nat cl hb.1
        (fun t ht => (horizontal_domain_at A t y).mpr (seg t ⟨ht.1,ht.2.trans_lt hb.2⟩))
        (start y hy) (tr y hy) hit
    · exfalso
      apply out
      use -y
      refine ⟨⟨⟨by linarith [hy.2],by linarith [hy.1]⟩,p,ps,⟨T,tp,seg,?_,?_,lim⟩⟩,by simp⟩
      · simpa [f,horizontal_at] using start y hy
      · intro t ht hit
        exact ex ⟨t,ht,by simpa [f,horizontal_at] using hit⟩

end Teichmuller.Hubbard
