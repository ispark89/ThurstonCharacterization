/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.Contraction
public import Foundations.TeichmullerSpaces.Gardiner.Duality
public import Foundations.TeichmullerSpaces.Gardiner.SharpTensor
public import Foundations.TeichmullerSpaces.Extremal.AscoliExtremal
public import Foundations.TeichmullerSpaces.Hubbard.Defs
public import Foundations.Quasiconformal.Tensor.SurfaceTensors
public import Foundations.Quasiconformal.Rings.UnitRigidity

@[expose] public section
/-! # Gardiner's existence argument for a marked surface

All statements here are independent of the Teichmüller existence axiom.
The remaining analytic inputs are displayed separately: compactness of
the marked representative families, the geometric cotangent pairing,
integration of infinitesimally trivial directions, and the relative
coefficient estimate for compositions on a surface. -/
open Surface Surface.FiniteType Teichmuller.Extremal Quasiconformal.Tensor
open Quasiconformal.Rings Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

/-- A coefficient and a genuine representative of the prescribed marking. -/
structure MarkedSolution (M N : MarkedRiemannSurface S P) where
  h : M.X ≃ₜ N.X
  orient : IsOrientationPreservingMarking (M.f.trans h)
  iso : SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P
  μ : Ball M.X
  solves : Solves μ h

def MarkedSolution.Extremal (a : MarkedSolution M N) : Prop :=
  ∀ b : MarkedSolution M N, ‖a.μ.val‖ ≤ ‖b.μ.val‖

theorem MarkedSolution.represents (a : MarkedSolution M N) :
    RepresentsQC M N ((1+‖a.μ.val‖)/(1-‖a.μ.val‖)) :=
  ⟨a.h,a.solves.ring,a.orient,a.iso⟩

/-- Convert a genuine minimum of the ring distortion to a minimum of
the coefficient norm. The sharp bound, not merely qualitative QC, is needed. -/
theorem minimum_solution {K : ℝ} (ex : RepresentsQC M N K)
    (low : ∀ J, RepresentsQC M N J → K ≤ J) :
    ∃ a : MarkedSolution M N, a.Extremal := by
  obtain ⟨g,q,o,i⟩ := ex
  obtain ⟨μ,b,s⟩ := fixed_tensor_sharp M.f M.orientation g o q
  refine ⟨⟨g,o,i,μ,s⟩,fun a => ?_⟩
  have h := low _ a.represents
  have h' := (le_div_iff₀ (sub_pos.mpr a.μ.property.2)).mp h
  refine b.trans ?_
  exact (div_le_iff₀ (by linarith [q.1] : 0 < K+1)).mpr (by nlinarith)

variable [CompactSpace S]

/-- Gardiner's compactness step for a prescribed marked family.
The normal-family hypotheses are the same ones used by AscoliExtremal. -/
theorem minimum_solution_of_stable_limits {K₀ : ℝ} (ex : RepresentsQC M N K₀)
    (eq : EquiRepresentatives M N K₀) (rev : EquiRepresentatives N M K₀)
    (stable : ∀ K ≤ K₀, StableRepresentativeLimits M N K) :
    ∃ a : MarkedSolution M N, a.Extremal := by
  obtain ⟨K,h,b⟩ := attainment_of_stable_limits ex eq rev stable
  exact minimum_solution h b

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q]

/-- The infinitesimal kernel is integrable to first order by trivial
marked self-maps. This is Gardiner's Theorem 7. Its conclusion uses a
uniform norm over all parameters, not weak convergence. -/
def TrivialDirections (D : Pairing (tensors M.X) Q) : Prop :=
  ∀ η : tensors M.X, D.eval η = 0 →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ (t : ℝ) (u : MarkedSolution M M),
      0 < t ∧ t ≤ δ ∧ ‖asTensor u.μ - (t:ℂ) • η‖ ≤ t*ε

/-- The local chain rule transfers an a.e. estimate for the relative
coefficient to the composed map in the marking class. It is isolated
from the integrability of infinitesimally trivial directions. -/
def RelativeControl (a : MarkedSolution M N) : Prop :=
  ∀ u : MarkedSolution M M, ∃ b : MarkedSolution M N,
    b.h = u.h.symm.trans a.h ∧
    ∀ r : ℝ, 0 ≤ r →
      (∀ p : Param M.X, ∀ᵐ z : ℂ,
        ‖(a.μ.val p z-u.μ.val p z)/(1-conj (u.μ.val p z)*a.μ.val p z)‖ ≤ r) →
      ‖b.μ.val‖ ≤ r

/-- The equality case of the integral bound in the actual cotangent model.
This must identify the norming differential with a genuine unit-area
intrinsic differential. -/
def CotangentEquality (D : Pairing (tensors M.X) Q) : Prop :=
  ∀ (μ : Ball M.X) (q : Q), 0 < ‖μ.val‖ → ‖q‖ = 1 →
    D.eval (asTensor μ) q = ‖μ.val‖ →
    ∃ φ : QuadraticDifferential (M.f '' P),
      φ.area univ = 1 ∧ TensorOf φ ‖μ.val‖ μ

omit [CompactSpace S] [FiniteDimensional ℝ Q] in
/-- Gardiner's variation decreases the essential supremum even when it
is nowhere attained. The estimates apply in every finite holomorphic
parameter, including the exceptional critical-point null sets. -/
theorem infinitesimal_minimum (D : Pairing (tensors M.X) Q)
    (a : MarkedSolution M N) (opt : a.Extremal)
    (triv : TrivialDirections D) (rel : RelativeControl a) :
    ∀ ν : tensors M.X, D.eval ν = D.eval (asTensor a.μ) → ‖asTensor a.μ‖ ≤ ‖ν‖ := by
  intro ν e
  by_contra! bad
  let k := ‖asTensor a.μ‖
  let l := ‖ν‖
  have ln : 0 ≤ l := norm_nonneg _
  have kl : l < k := bad
  have kp : 0 < k := ln.trans_lt kl
  have kt : k < 1 := a.μ.property.2
  let η := asTensor a.μ - ν
  have zero : D.eval η = 0 := by rw [show η = asTensor a.μ - ν from rfl,map_sub,e,sub_self]
  let ε := (k-l)/2
  let δ := min (1/4) ((1-k^2)*k*(k-l)/18)
  have hkk : 0 < 1-k^2 := by nlinarith
  have ep : 0 < ε := by dsimp [ε]; positivity
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨t,u,tp,td,err⟩ := triv η zero ε δ ep dp
  have t₁ : t ≤ 1/4 := td.trans (min_le_left _ _)
  have t₂ : 9*t ≤ (1-k^2)*k*(k-l)/2 := by
    have h := td.trans (min_le_right _ _)
    linarith
  obtain ⟨r,rn,rk,bd⟩ := uniform_decrease kp kt ln kl tp t₁ t₂
  obtain ⟨b,_,control⟩ := rel u
  have localbd (p : Param M.X) : ∀ᵐ z : ℂ,
      ‖(a.μ.val p z-u.μ.val p z)/(1-conj (u.μ.val p z)*a.μ.val p z)‖ ≤ r := by
    let d : Ambient M.X := (asTensor u.μ - (t:ℂ) • η).val
    have n : ‖d p‖ ≤ t*ε := (d.norm_coe_le_norm p).trans err
    have na := a.μ.val.norm_coe_le_norm p
    have nv := ν.val.norm_coe_le_norm p
    have ae₁ := Surface.Beltrami.ae_bound (a.μ.val p)
    have ae₂ := Surface.Beltrami.ae_bound (ν.val p)
    have ae₃ := Surface.Beltrami.ae_bound (d p)
    have sub₁ : ∀ᵐ z : ℂ, η.val p z = a.μ.val p z - ν.val p z :=
      Lp.coeFn_sub (a.μ.val p) (ν.val p)
    have sm : ∀ᵐ z : ℂ, ((t:ℂ) • η.val p : Planar) z = (t:ℂ)*η.val p z :=
      Lp.coeFn_smul (t:ℂ) (η.val p)
    have sub₂ : ∀ᵐ z : ℂ, d p z = u.μ.val p z - ((t:ℂ) • η.val p : Planar) z :=
      Lp.coeFn_sub (u.μ.val p) ((t:ℂ) • η.val p)
    filter_upwards [ae₁,ae₂,ae₃,sub₁,sm,sub₂] with z a₀ v₀ d₀ h₁ h₂ h₃
    refine bd _ _ _ (a₀.trans na) (v₀.trans nv) ?_
    rw [h₂,h₁] at h₃
    rw [← h₃]
    have h := d₀.trans n
    dsimp [ε] at h
    simpa only [mul_div_assoc] using h
  exact rk.not_ge ((opt b).trans (control r rn localbd))

omit [CompactSpace S] in
/-- The final existence argument. It uses the independent compactness
step above and the infinitesimal inputs, never general Teichmüller
existence or invariance of domain. -/
theorem existence_of_minimum (D : Pairing (tensors M.X) Q)
    (a : MarkedSolution M N) (opt : a.Extremal)
    (triv : TrivialDirections D) (rel : RelativeControl a) (eq : CotangentEquality D) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  let k := ‖a.μ.val‖
  let K := (1+k)/(1-k)
  have kn : 0 ≤ k := norm_nonneg _
  have kl : k < 1 := a.μ.property.2
  have qc : RingQC K a.h := a.solves.ring
  have inv := qc.inverse M.f M.orientation a.orient
  refine ⟨K,a.h,a.orient,a.iso,qc,inv,?_⟩
  by_cases hzero : k = 0
  · have hK : K = 1 := by simp [K,hzero]
    have conf := (hK ▸ qc).biholomorphic_one M.f M.orientation a.h a.orient
    exact Or.inl ⟨hK,conf⟩
  · have kp : 0 < k := lt_of_le_of_ne kn (Ne.symm hzero)
    have Kp : 1 < K := (lt_div_iff₀ (sub_pos.mpr kl)).mpr (by linarith)
    obtain ⟨q,qn,hq⟩ := D.hamilton_differential (asTensor a.μ) kp
      (infinitesimal_minimum D a opt triv rel)
    obtain ⟨φ,area,dir⟩ := eq a.μ q kp qn hq
    have hK : (K-1)/(K+1) = k := by
      dsimp [K]
      field_simp [show 1-k ≠ 0 by linarith, show 1+k+ (1-k) ≠ 0 by ring_nf; norm_num]
      ring
    exact Or.inr ⟨Kp,φ,a.μ,area,hK.symm ▸ dir,a.solves⟩

/-- Combine the compactness and variation arguments without importing
Teichmüller existence. The analytic prerequisites are explicit. -/
theorem existence_of_stable_limits (D : Pairing (tensors M.X) Q)
    {K₀ : ℝ} (ex : RepresentsQC M N K₀)
    (equi : EquiRepresentatives M N K₀) (rev : EquiRepresentatives N M K₀)
    (stable : ∀ K ≤ K₀, StableRepresentativeLimits M N K)
    (triv : TrivialDirections D)
    (rel : ∀ a : MarkedSolution M N, RelativeControl a)
    (eq : CotangentEquality D) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  obtain ⟨a,opt⟩ := minimum_solution_of_stable_limits ex equi rev stable
  exact existence_of_minimum D a opt triv (rel a) eq


end Teichmuller.Gardiner
end
