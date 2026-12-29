/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticBase
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
/-! # Pulling back null sets by a rational map

The affine map is a local diffeomorphism off the poles and critical
points. A countable basis lets us use the local inverses to pull back
a null set, without assuming that the forward map is globally injective.
-/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology TopologicalSpace
open scoped Thurston.Sphere OnePoint Manifold

namespace Surface.Beltrami
open SphereQuadratic SphereQuadratic.AreaFormula
variable {R : Y → Y}

theorem cofinite_nonpole (fin : ∀ w, (R ⁻¹' {w}).Finite) :
    ∀ᶠ z : ℂ in cofinite, R ↑z ≠ ∞ :=
  ((fin ∞).preimage OnePoint.coe_injective.injOn).eventually_cofinite_notMem

theorem measurable_deriv (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite) :
    Measurable (fun z : ℂ => localDeriv R ↑z) :=
  measurable_of_countable_not_continuousAt (eventually_cofinite.mp
    ((cofinite_nonpole fin).mono fun z hz => (localDeriv_analytic r z hz).continuousAt)).countable

open Polynomial Ramification in
/-- The Wronskian of a reduced nonconstant rational function is nonzero.
Its roots and the poles are the only exceptions needed in the affine chart. -/
theorem cofinite_deriv_ne (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite) :
    ∀ᶠ z : ℂ in cofinite, localDeriv R ↑z ≠ 0 := by
  classical
  obtain ⟨p,q,hq,cop,eq⟩ := r.2
  have hw : wr p q ≠ 0 := by
    intro e
    rw [wr, sub_eq_zero] at e
    have aux {u : ℂ[X]} (d : u ∣ derivative u) : derivative u = 0 := by
      by_contra ne
      exact (natDegree_derivative_lt (derivative_ne_zero.mp ne)).not_ge (natDegree_le_of_dvd d ne)
    have cp := eq_C_of_derivative_eq_zero
      (aux (cop.dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_right _ _)))
    have cq := eq_C_of_derivative_eq_zero
      (aux (cop.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left _ _)))
    let v : Y := ((p.coeff 0 / q.coeff 0 : ℂ) : Y)
    obtain ⟨z,hz⟩ := (((fin ∞).union (fin v)).preimage OnePoint.coe_injective.injOn).exists_notMem
    apply hz
    change R ↑z = ∞ ∨ R ↑z = v
    rw [eq]
    split
    · exact Or.inl rfl
    · exact Or.inr (congrArg OnePoint.some (by
        rw [congrArg (eval z) cp, congrArg (eval z) cq, eval_C, eval_C]))
  filter_upwards [cofinite_nonpole fin,
    (wr p q).roots.toFinset.finite_toSet.eventually_cofinite_notMem] with z hz h
  have qz : q.eval z ≠ 0 := fun e => hz (by rw [eq, ite_eq_left e])
  have wz : (wr p q).eval z ≠ 0 :=
    fun e => h (Multiset.mem_toFinset.mpr ((mem_roots hw).mpr e))
  rw [wr, eval_sub, eval_mul, eval_mul] at wz
  have germ : affine R =ᶠ[𝓝 z] fun w => p.eval w / q.eval w := by
    filter_upwards [q.differentiable.continuous.continuousAt.eventually_ne qz] with w nw
    rw [affine, eq, ite_eq_right nw, south_coe]
  have df := (p.hasStrictDerivAt z).div (q.hasStrictDerivAt z) qz
  rw [(der r z hz).hasDerivAt.unique (df.hasDerivAt.congr_of_eventuallyEq germ)]
  exact div_ne_zero wz (pow_ne_zero _ qz)

theorem ae_deriv_ne (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite) :
    ∀ᵐ z : ℂ, localDeriv R ↑z ≠ 0 :=
  ae_of_cofinite (cofinite_deriv_ne r fin)

/-- Inverse branches carry null sets to null sets. A countable basis
allows all such neighborhoods to be used simultaneously almost everywhere. -/
theorem ae_preimage_on_regular (f : ℂ → ℂ)
    {s : Set ℂ} (hs : volume s = 0) :
    ∀ᵐ z : ℂ, (∃ d, HasStrictDerivAt f d z ∧ d ≠ 0) → f z ∉ s := by
  let E := {z : ℂ | f z ∈ s ∧ ∃ d, HasStrictDerivAt f d z ∧ d ≠ 0}
  have good : ∀ᵐ z : ℂ, ∀ U ∈ countableBasis ℂ, volume (U ∩ E) = 0 → z ∉ U ∩ E := by
    refine (ae_ball_iff (countable_countableBasis ℂ)).mpr fun U _ => ?_
    by_cases h : volume (U ∩ E) = 0
    · exact (show ∀ᵐ z : ℂ, z ∉ U ∩ E from compl_mem_ae_iff.mpr h).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [good] with z h hz
  intro zs
  obtain ⟨d,df,dn⟩ := hz
  let g := HasStrictDerivAt.localInverse f d z df dn
  have inv : ∀ᶠ w in 𝓝 z, g (f w) = w := df.eventually_left_inverse dn
  obtain ⟨U,hu,zu,left⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp inv
  refine h U hu ?_ ⟨zu,zs,d,df,dn⟩
  have dg : DifferentiableOn ℝ g (f '' (U ∩ E)) := by
    rintro _ ⟨w,⟨wu,_,a,da,an⟩,rfl⟩
    have loc : ∀ᶠ t in 𝓝 w, g (f t) = t :=
      ((isOpen_of_mem_countableBasis hu).eventually_mem wu).mono fun _ ht => left ht
    exact ((da.to_local_left_inverse an loc).hasDerivAt.differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have null : volume (f '' (U ∩ E)) = 0 :=
    measure_mono_null (by rintro _ ⟨w,hw,rfl⟩; exact hw.2.1) hs
  have sub : U ∩ E ⊆ g '' (f '' (U ∩ E)) :=
    fun w hw => ⟨f w, mem_image_of_mem f hw, left hw.1⟩
  exact measure_mono_null sub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume dg null)

/-- Almost-everywhere regularity upgrades the restricted conclusion to a
global statement about preimages of null sets. -/
theorem preimage_null_of_ae_regular {f : ℂ → ℂ}
    (reg : ∀ᵐ z : ℂ, ∃ d, HasStrictDerivAt f d z ∧ d ≠ 0)
    {s : Set ℂ} (hs : volume s = 0) : volume (f ⁻¹' s) = 0 := by
  apply compl_mem_ae_iff.mp
  filter_upwards [reg, ae_preimage_on_regular f hs] with z hz h
  exact h hz

/-- Composition with the affine map respects equality almost everywhere. -/
theorem nonsingular (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite) :
    QuasiMeasurePreserving (affine R) volume volume := by
  have mr : Measurable (affine R) := measurable_of_countable_not_continuousAt
    (eventually_cofinite.mp ((cofinite_nonpole fin).mono
      fun z h => (affine_analytic r.mdifferentiable z h).continuousAt)).countable
  refine ⟨mr.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s ms hs
  rw [Measure.map_apply mr ms]
  refine preimage_null_of_ae_regular ?_ hs
  filter_upwards [ae_of_cofinite (cofinite_nonpole fin), ae_deriv_ne r fin] with z hz nz
  exact ⟨_, der r z hz, nz⟩

end Surface.Beltrami
