/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
open Surface
/-! # Beltrami tensors in holomorphic coordinates

Use all finite holomorphic parametrizations of open subsets of the plane.
This includes ordinary inverse charts and their images under a finite
holomorphic map. Each parameter domain carries an element of planar L∞,
extended by zero. The overlap law has weight conjugate(h')/h'.
The norm on the ambient bounded product is the uniform norm.
-/
open Surface Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor

variable {X Y Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- A finite local parameter with its open domain. -/
structure Param (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  U : Set ℂ
  op : IsOpen U
  f : ℂ → X
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U
  fin : ∀ x, (U ∩ (f ⁻¹' {x})).Finite

/-- The ordinary coordinate on a surface always supplies a test. -/
def localParam [IsManifold 𝓘(ℂ) ω X] (x : X) : Param X where
  U := (chartAt ℂ x).target
  op := (chartAt ℂ x).open_target
  f := (chartAt ℂ x).symm
  hol := by
    let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
    exact (mdifferentiable_chart (I := 𝓘(ℂ)) x).2
  fin y := by
    apply Set.Subsingleton.finite
    rintro z ⟨hz,hz'⟩ w ⟨hw,hw'⟩
    exact (chartAt ℂ x).symm.injOn hz hw
      ((show (chartAt ℂ x).symm z = y from hz').trans (show (chartAt ℂ x).symm w = y from hw').symm)

/-- Discrete index space for the bounded product. -/
instance paramTopology : TopologicalSpace (Param X) := ⊥
instance paramDiscrete : DiscreteTopology (Param X) := ⟨rfl⟩

abbrev Planar := Lp ℂ ⊤ (volume : Measure ℂ)
abbrev Ambient (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  BoundedContinuousFunction (Param X) Planar

/-- The first condition fixes the extension off the parameter domain.
The second is tensorial compatibility on every open overlap. -/
def Compatible (a : Ambient X) : Prop :=
  (∀ p : Param X, ∀ᵐ z : ℂ, z ∉ p.U → a p z = 0) ∧
  ∀ (p q : Param X) (D : Set ℂ), IsOpen D → D ⊆ p.U →
    ∀ h : ℂ → ℂ, DifferentiableOn ℂ h D → MapsTo h D q.U →
      EqOn p.f (q.f ∘ h) D →
      ∀ᵐ z : ℂ, z ∈ D → a p z = a q (h z) * conj (deriv h z) / deriv h z

abbrev Ball (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  {a : Ambient X // Compatible a ∧ ‖a‖ < 1}

/-- A holomorphic coefficient germ in uniform norm, with one common
parameter neighborhood for all coordinates. -/
def Family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : E) (m : E → Ball X) : Prop :=
  ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ (fun s => (m s).val) z

theorem local_norm (μ : Ball X) (p : Param X) : ‖μ.val p‖ < 1 :=
  lt_of_le_of_lt (μ.val.norm_coe_le_norm p) μ.property.2

variable {R : X → Y} (r : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R)
  (fin : ∀ y, (R ⁻¹' {y}).Finite)

def post (p : Param X) : Param Y where
  U := p.U
  op := p.op
  f := R ∘ p.f
  hol := r.comp_mdifferentiableOn p.hol
  fin y := by
    apply ((fin y).biUnion (fun x _ => p.fin x)).subset
    exact fun z hz => mem_iUnion.mpr ⟨p.f z, mem_iUnion.mpr ⟨hz.2, hz.1, rfl⟩⟩

def pull : Ambient Y →L[ℂ] Ambient X :=
  BoundedContinuousFunction.compContinuousCLM Planar ℂ
    ⟨post r fin, continuous_of_discreteTopology⟩

theorem pull_norm : ‖pull r fin‖ ≤ 1 :=
  (pull r fin).opNorm_le_bound zero_le_one (fun μ => by
    rw [one_mul]
    exact BoundedContinuousFunction.norm_compContinuous_le μ
      ⟨post r fin, continuous_of_discreteTopology⟩)

theorem pull_compatible {a : Ambient Y} (ha : Compatible a) :
    Compatible (pull r fin a) := by
  refine ⟨fun p => ha.1 (post r fin p), ?_⟩
  intro p q D hD sub h dh mh eh
  exact ha.2 (post r fin p) (post r fin q) D hD sub h dh mh
    (fun z hz => congrArg R (eh hz))

def pullBall (μ : Ball Y) : Ball X :=
  ⟨pull r fin μ.val, pull_compatible r fin μ.property.1,
    lt_of_le_of_lt (BoundedContinuousFunction.norm_compContinuous_le μ.val
      ⟨post r fin, continuous_of_discreteTopology⟩) μ.property.2⟩

theorem pull_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E} {m : E → Ball Y} (hm : Family t m) : Family t (pullBall r fin ∘ m) :=
  hm.mono fun z h => (pull r fin).differentiable.differentiableAt.comp z h

/-- The formula in local coordinates follows from the compatibility
equation, even for a ramified local expression h. -/
theorem pull_formula (μ : Ball Y) (p : Param X) (q : Param Y)
    {D : Set ℂ} (od : IsOpen D) (sub : D ⊆ p.U)
    (h : ℂ → ℂ) (dh : DifferentiableOn ℂ h D) (mh : MapsTo h D q.U)
    (diagram : EqOn (R ∘ p.f) (q.f ∘ h) D) :
    ∀ᵐ z : ℂ, z ∈ D → (pullBall r fin μ).val p z =
      μ.val q (h z) * conj (deriv h z) / deriv h z :=
  μ.property.1.2 (post r fin p) q D od sub h dh mh diagram

theorem pull_comp {G : Y → Z} (g : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (fg : ∀ z, (G ⁻¹' {z}).Finite) (μ : Ball Z) :
    pullBall r fin (pullBall g fg μ) =
      pullBall (g.comp r) (fun z => (fg z).preimage' (fun y _ => fin y)) μ := by
  rfl

end Quasiconformal.Tensor
end
