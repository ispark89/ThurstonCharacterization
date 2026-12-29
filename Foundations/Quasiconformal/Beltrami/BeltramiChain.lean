/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.Wirtinger
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticBase

@[expose] public section
/-! # Wirtinger derivatives and pullback of the Beltrami equation

The chain rule uses the real Fréchet derivative in affine coordinates.
Null sets pull back by quasi-measure-preservation. At a critical point
both Wirtinger derivatives of the composite vanish. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold ComplexConjugate
noncomputable section
namespace Surface.Beltrami
open SphereQuadratic SphereQuadratic.AreaFormula

/-- The pointwise a.e. equation. Regularity, when required, is separate. -/
def Equation (μ : ℂ → ℂ) (u : Y → Y) : Prop :=
  ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (affine u) z ∧
    dbar (fderiv ℝ (affine u) z) = μ z * dz (fderiv ℝ (affine u) z)

private theorem split_real (L : ℂ →L[ℝ] ℂ) (d : ℂ) :
    L d = d.re * L 1 + d.im * L Complex.I := by
  have e : d = d.re • (1 : ℂ) + d.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    L d = L (d.re • (1 : ℂ) + d.im • Complex.I) := congrArg L e
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- The two Wirtinger coefficients transform by multiplication by
the derivative and its conjugate, respectively. -/
theorem wirtinger_comp (L : ℂ →L[ℝ] ℂ) (R : Y → Y) (z : ℂ) :
    dz (L.comp (jac R z)) = dz L * localDeriv R z ∧
    dbar (L.comp (jac R z)) = dbar L * conj (localDeriv R z) := by
  let d := localDeriv R z
  have apply_jac (x : ℂ) : (L.comp (jac R z)) x = L (x * d) := rfl
  change dz _ = dz L * d ∧ dbar _ = dbar L * conj d
  simp only [dz, dbar, apply_jac, one_mul, split_real L d, split_real L (Complex.I * d),
    Complex.I_mul_re, Complex.I_mul_im]
  constructor <;> apply Complex.ext <;> simp <;> ring

/-- Pull a solution back by a rational branched cover, using the same
coefficient formula as the quadratic-differential pairing. -/
theorem equation_comp {R : Y → Y} (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite)
    (ns : QuasiMeasurePreserving (affine R) volume volume) {μ ν : ℂ → ℂ}
    {u : Y → Y} (sol : Equation μ u) (eq : ν =ᵐ[volume] beltramiPull R μ) :
    Equation ν (u ∘ R) := by
  have off : ∀ᶠ z : ℂ in cofinite, R z ≠ ∞ :=
    ((fin ∞).preimage OnePoint.coe_injective.injOn).eventually_cofinite_notMem
  filter_upwards [ae_of_cofinite off, ns.ae sol, eq] with z hz hu he
  have germ : affine (u ∘ R) =ᶠ[𝓝 z] affine u ∘ affine R := by
    filter_upwards [(r.1.comp (OnePoint.continuous_coe (X := ℂ))).continuousAt.eventually_ne hz]
      with w hw
    have e : R w = (affine R w : Y) :=
      (south.left_inv (show R w ∈ south.source by rwa [south_source])).symm
    exact congrArg (fun p => south (u p)) e
  have df : HasFDerivAt (affine R) (jac R z) z :=
    (der r z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have dc := (hu.1.hasFDerivAt.comp z df).congr_of_eventuallyEq germ
  refine ⟨dc.differentiableAt, ?_⟩
  rw [dc.fderiv]
  obtain ⟨p, q⟩ := wirtinger_comp (fderiv ℝ (affine u) (affine R z)) R z
  rw [p, q, he, beltramiPull, hu.2]
  by_cases h : localDeriv R z = 0
  · simp [h]
  field_simp

end Surface.Beltrami
end
