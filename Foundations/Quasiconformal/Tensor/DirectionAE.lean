/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.StrebelTensor

@[expose] public section
open Surface Surface.FiniteType
/-! # Almost everywhere convergence of normalized quadratic tensors -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {P : Set X} {q : QuadraticDifferential P} {k : ℝ} {μ : Ball X}

/-- The signed Beltrami tensor defined by a quadratic differential. -/
def TensorOf (q : QuadraticDifferential P) (k : ℝ) (μ : Ball X) : Prop :=
  ‖μ.val‖ ≤ k ∧ ∀ (p : Param X), ∀ᵐ z : ℂ, z ∈ p.U →
    ∀ e : Coordinate X, p.f z ∈ e.val.source →
      let v := q.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2
      μ.val p z = -(k:ℂ) * conj v / (‖v‖ : ℂ)

theorem tensorOf_exists [T2Space X] [IsManifold 𝓘(ℂ) ω X]
    (fin : P.Finite) (q : QuadraticDifferential P) (kn : 0 ≤ k) (kl : k < 1) :
    ∃ μ : Ball X, TensorOf q k μ :=
  quadratic_tensor fin q kn kl

theorem TensorOf.cylinder [IsManifold 𝓘(ℂ) ω X] (h : TensorOf q k μ) (A : Cylinder P)
    (hor : q.horizontal A) (U : Set ℂ) (op : IsOpen U) (sub : U ⊆ strip A.h)
    (inj : InjOn A.g U) :
    ∀ᵐ z : ℂ, z ∈ U → μ.val (cylinderParam A U op sub inj) z = -(k:ℂ) := by
  filter_upwards [h.2 (cylinderParam A U op sub inj)] with z b hz
  let e : Coordinate X := ⟨chartAt ℂ (A.g z),chart_mem_atlas _ _⟩
  have he : A.g z ∈ e.val.source := mem_chart_source _ _
  have hq := b hz e he
  change μ.val _ z = -(k:ℂ) * conj (q.coeff e (e.val (A.g z)) * deriv (e.val ∘ A.g) z ^ 2) /
    (‖q.coeff e (e.val (A.g z)) * deriv (e.val ∘ A.g) z ^ 2‖ : ℂ) at hq
  simpa [hor z (sub hz) e he] using hq

/-- At a critical point of the parameter, every pullback vanishes.
Elsewhere away from the finite exceptional set, normalization is continuous. -/
theorem TensorOf.tendsto (h : TensorOf q k μ)
    {a : ℕ → Ball X} {b : ℕ → QuadraticDifferential P}
    (ha : ∀ n, TensorOf (b n) k (a n)) {E : Set X} (fin : E.Finite)
    (nz : ∀ x ∉ E, ∀ e : Coordinate X, x ∈ e.val.source → q.coeff e (e.val x) ≠ 0)
    (conv : ∀ x ∉ E, ∀ e : Coordinate X, x ∈ e.val.source →
      Tendsto (fun n => (b n).coeff e (e.val x)) atTop (𝓝 (q.coeff e (e.val x))))
    (p : Param X) : ∀ᵐ z : ℂ, Tendsto (fun n => (a n).val p z) atTop (𝓝 (μ.val p z)) := by
  have bad : (p.U ∩ p.f ⁻¹' E).Finite := by
    apply (fin.biUnion (fun x _ => p.fin x)).subset
    exact fun z hz => mem_iUnion₂.mpr ⟨p.f z,hz.2,hz.1,rfl⟩
  filter_upwards [compl_mem_ae_iff.mpr (bad.measure_zero volume),h.2 p,
    ae_all_iff.mpr (fun n => (ha n).2 p),μ.property.1.1 p,
    ae_all_iff.mpr (fun n => (a n).property.1.1 p)] with z ok eq all off offs
  by_cases hz : z ∈ p.U
  · have out : p.f z ∉ E := fun u => ok ⟨hz,u⟩
    let e : Coordinate X := ⟨chartAt ℂ (p.f z),chart_mem_atlas _ _⟩
    have he : p.f z ∈ e.val.source := mem_chart_source _ _
    simp only [eq hz e he,fun n => all n hz e he]
    by_cases dz : deriv (e.val ∘ p.f) z = 0
    · simp [dz]
    have l := (conv _ out e he).mul_const (deriv (e.val ∘ p.f) z ^ 2)
    exact ((continuous_star.continuousAt.tendsto.comp l).const_mul (-(k:ℂ))).div
      (Complex.continuous_ofReal.continuousAt.tendsto.comp l.norm)
      (by simpa using mul_ne_zero (nz _ out e he) (pow_ne_zero 2 dz))
  · simp only [off hz,fun n => offs n hz]
    exact tendsto_const_nhds

end Quasiconformal.Tensor
end
