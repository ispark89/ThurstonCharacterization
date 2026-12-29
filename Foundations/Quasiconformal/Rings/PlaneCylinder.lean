/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.ExtremalReduction

@[expose] public section
open Surface Surface.FiniteType
/-! # A bounded plane model of an embedded cylinder

The exponential strip model has the same fibers as the original parametrization.
The resulting map descends to an injection on a round annulus. Local inverses
of the exponential prove holomorphy without choosing a global logarithm.
-/
open Thurston Set Filter Topology
open scoped Manifold

namespace Quasiconformal.Rings
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

private theorem descend_strip {h : ℝ} {g : ℂ → X}
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (strip h))
    {f d : ℂ → ℂ} (df : ∀ z, HasStrictDerivAt f (d z) z) (nz : ∀ z, d z ≠ 0)
    (fibers : ∀ z ∈ strip h, ∀ t ∈ strip h, g z = g t ↔ f z = f t) :
    ∃ p : ℂ → X, IsOpen (f '' strip h) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p (f '' strip h) ∧ InjOn p (f '' strip h) ∧
      p '' (f '' strip h) = g '' strip h := by
  let p := g ∘ Function.invFunOn f (strip h)
  have eq (z : ℂ) (hz : z ∈ strip h) : p (f z) = g z := by
    obtain ⟨inside,right⟩ := Function.invFunOn_pos
      (show ∃ t ∈ strip h, f t = f z from ⟨z,hz,rfl⟩)
    exact (fibers _ inside z hz).mpr right
  have op : IsOpen (strip h) := isOpen_lt Complex.continuous_im.abs continuous_const
  refine ⟨p, isOpenMap_of_hasStrictDerivAt df nz _ op, ?_, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    let u := (df z).localInverse f (d z) z (nz z)
    have val : u (f z) = z := ((df z).eventually_left_inverse (nz z)).self_of_nhds
    have du : DifferentiableAt ℂ u (f z) :=
      ((df z).to_localInverse (nz z)).hasDerivAt.differentiableAt
    have mem : u (f z) ∈ strip h := val.symm ▸ hz
    have dg := hol.mdifferentiableAt (op.mem_nhds mem)
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (dg.comp (f z) du.mdifferentiableAt).congr_of_eventuallyEq
    filter_upwards [du.continuousAt.eventually (op.eventually_mem mem),
      (df z).eventually_right_inverse (nz z)] with w hw right
    exact (congrArg p right.symm).trans (eq _ hw)
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨t,ht,rfl⟩ same
    rw [eq _ hz,eq _ ht] at same
    exact (fibers z hz t ht).mp same
  · rw [Set.image_image]
    exact Set.image_congr fun z hz => eq z hz

/-- Every conformally embedded cylinder admits a model of the same modulus
inside any unit ball of the complex plane. The parametrization is required
to be holomorphic and injective only on the annular region. -/
theorem plane_model (A : Cylinder (∅ : Set X)) (w : ℂ) :
    ∃ (B : Cylinder (∅ : Set ℂ)) (p : ℂ → X),
      IsOpen B.region ∧ B.region ⊆ Metric.ball w 1 ∧ B.modulus = A.modulus ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p B.region ∧ InjOn p B.region ∧
      p '' B.region = A.region := by
  let k : ℝ := 2 * Real.pi / A.c
  have kp : 0 < k := div_pos (mul_pos (by norm_num) Real.pi_pos) A.cpos
  let a := (k : ℂ) * Complex.I
  let b : ℂ := ((A.h / 2 * k : ℝ) : ℂ)
  let f (z : ℂ) := w + Complex.exp (z * a - b)
  let d (z : ℂ) := Complex.exp (z * a - b) * a
  have an : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr kp.ne') Complex.I_ne_zero
  have period : (A.c : ℂ) * a = 2 * (Real.pi : ℂ) * Complex.I := by
    unfold a k
    rw [← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ A.cpos.ne']
    push_cast
    rfl
  have df (z : ℂ) : HasStrictDerivAt f (d z) z := by
    simpa only [one_mul, id_eq, d, f] using
      (HasStrictDerivAt.cexp (((hasStrictDerivAt_id z).mul_const a).sub_const b)).const_add w
  have nz (z : ℂ) : d z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) an
  have embedded (z t : ℂ) : f z = f t ↔ ∃ n : ℤ, z = t + (n : ℂ) * A.c := by
    unfold f
    rw [add_right_inj,Complex.exp_eq_exp_iff_exists_int,← period]
    apply exists_congr
    intro n
    constructor
    · intro he
      apply mul_right_cancel₀ an
      rw [add_mul,mul_assoc]
      linear_combination he
    · rintro rfl
      rw [add_mul,mul_assoc]
      ring
  have small : f '' strip A.h ⊆ Metric.ball w 1 := by
    rintro _ ⟨z,hz,rfl⟩
    unfold f
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_exp,
      Real.exp_lt_one_iff,Complex.sub_re]
    have bound := (abs_lt.mp (show |z.im| < A.h / 2 from hz)).1
    have value : (z * a).re = -z.im * k := by simp [a]
    rw [value]
    exact sub_neg.mpr (mul_lt_mul_of_pos_right (neg_lt.mp bound) kp)
  let B : Cylinder (∅ : Set ℂ) := {
    h := A.h
    c := A.c
    hpos := A.hpos
    cpos := A.cpos
    g := f
    hol := (show Differentiable ℂ f from
      fun z => (df z).hasDerivAt.differentiableAt).mdifferentiable.mdifferentiableOn
    avoids := fun _ _ => notMem_empty _
    embedded := fun z _ t _ => embedded z t }
  obtain ⟨p,op,hol,inj,im⟩ := descend_strip A.hol df nz
    (fun z hz t ht => (A.embedded z hz t ht).trans (embedded z t).symm)
  exact ⟨B,p,op,small,rfl,hol,inj,im⟩

end Quasiconformal.Rings
