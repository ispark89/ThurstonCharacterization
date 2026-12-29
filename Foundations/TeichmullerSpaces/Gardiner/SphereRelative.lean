/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AECompose
public import TeichmullerSpace.RelTransport
public import Foundations.Quasiconformal.Rings.InverseRing
public import Foundations.Quasiconformal.BeltramiEquation
public import Foundations.TeichmullerSpaces.Gardiner.Contraction
public import Foundations.TeichmullerSpaces.Gardiner.SpherePairing

@[expose] public section
/-! # Relative coefficients for normalized sphere maps

Extract the coefficient of the actual relative map from the exact
pointwise denominator estimate, without a Teichmüller metric or a
moduli-space chart. Then apply the uniform norm-decreasing variation.
-/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Manifold Thurston.Sphere OnePoint ComplexConjugate
noncomputable section
namespace Surface.Beltrami
open Weyl

/-- Construct a genuine normalized solution of the relative equation
with the asserted norm bound. -/
theorem relative_solution_of_pointwise (μ ν : Disk) {r : ℝ}
    (rn : 0 ≤ r) (rl : r < 1)
    (h : ∀ᵐ z : ℂ, ‖(ν.val z-μ.val z)/(1-conj (μ.val z)*ν.val z)‖ ≤ r) :
    ∃ ω : Disk, ‖ω.val‖ ≤ r ∧
      (solution ω).val = (solution μ).val.symm.trans (solution ν).val := by
  let g := (solution μ).val.symm.trans (solution ν).val
  have hg (x : Y) (a : (solution μ).val x = x) (b : (solution ν).val x = x) :
      g x = x := by rw [show g x = (solution ν).val ((solution μ).val.symm x) from rfl,
        (solution μ).val.symm_apply_eq.mpr a.symm,b]
  have a := normalized μ
  have b := normalized ν
  have normg : Normalized g := ⟨hg _ a.1 b.1,hg _ a.2.1 b.2.1,hg _ a.2.2 b.2.2⟩
  have p := (solution μ).property
  have q := (solution ν).property
  have rg := ((solution_dilatation μ).1.toFT.inverse (Homeomorph.refl Y)
    positiveId.oriented p.oriented).trans (solution_dilatation ν).1.toFT
  have qc := SphereQuadratic.RingQC.ofFT rg ((Positive.of_marking p).symm.trans
    (Positive.of_marking q)).marking
  have un : finitePlane g = univ := by
    apply eq_univ_of_forall
    intro z
    have hh := finite_image normg.2.2 z
    rwa [south_source] at hh
  have ad := finite_admissible g qc
  rw [un] at ad
  have bd : ∀ᵐ z : ℂ, z ∈ (univ : Set ℂ) →
      ‖dbar (fderiv ℝ (affine g) z)‖ ≤ r * ‖dz (fderiv ℝ (affine g) z)‖ :=
    (relative_bound_of_pointwise μ ν h).mono fun _ h _ => h
  obtain ⟨ω,hw,eq⟩ := (ad.sobolev isOpen_univ).coefficient isOpen_univ rn rl bd
  have sol : Solves ω.val g := by
    refine ⟨⟨_,qc⟩,?_⟩
    filter_upwards [ad.2.1,eq] with z d e
    exact ⟨d trivial,e trivial⟩
  exact ⟨ω,hw,(unique_solution sol normg).symm⟩

end Surface.Beltrami

namespace Teichmuller.Gardiner
open Surface.Beltrami

/-- The strict decrease step on the sphere for actual MRMT solutions.
The only approximation assumption is the displayed o(t) coefficient
estimate for a trial deformation. -/
theorem sphere_relative_decrease (μ u : Disk) (ν : Coeff) {t : ℝ}
    (kl : ‖ν‖ < ‖μ.val‖) (tp : 0 < t) (t₁ : t ≤ 1/4)
    (t₂ : 9*t ≤ (1-‖μ.val‖^2)*‖μ.val‖*(‖μ.val‖-‖ν‖)/2)
    (error : ‖u.val - (t:ℂ) • (μ.val-ν)‖ ≤ t*(‖μ.val‖-‖ν‖)/2) :
    ∃ ω : Disk, ‖ω.val‖ < ‖μ.val‖ ∧
      (solution ω).val = (solution u).val.symm.trans (solution μ).val := by
  have kp : 0 < ‖μ.val‖ := (norm_nonneg ν).trans_lt kl
  have kt : ‖μ.val‖ < 1 := mem_ball_zero_iff.mp μ.property
  obtain ⟨r,rn,rk,bd⟩ := uniform_decrease kp kt (norm_nonneg ν) kl tp t₁ t₂
  let d := u.val - (t:ℂ) • (μ.val-ν)
  have e : ∀ᵐ z : ℂ, ‖(μ.val z-u.val z)/(1-conj (u.val z)*μ.val z)‖ ≤ r := by
    filter_upwards [ae_bound μ.val,ae_bound ν,ae_bound d,Lp.coeFn_sub μ.val ν,
      Lp.coeFn_smul (t:ℂ) (μ.val-ν),Lp.coeFn_sub u.val ((t:ℂ) • (μ.val-ν))] with z a b c sub₁ sm sub₂
    refine bd _ _ _ a b ?_
    rw [Pi.smul_apply,smul_eq_mul,sub₁,Pi.sub_apply] at sm
    rw [Pi.sub_apply,sm] at sub₂
    change ‖d z‖ ≤ _ at c
    rw [← sub₂]
    exact c.trans error
  obtain ⟨ω,hw,eq⟩ := relative_solution_of_pointwise u μ rn (rk.trans kt) e
  exact ⟨ω,hw.trans_lt rk,eq⟩

/-- The remaining integration input on the sphere: the infinitesimal
kernel is represented to first order by marked-trivial solutions. -/
def SphereTrivialDirections (P : Set Y) : Prop :=
  ∀ η : Coeff, (∀ q : Surface.SphereQuadratic.Q P, sphereTest η q = 0) →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ (t : ℝ) (u : Disk), 0 < t ∧ t ≤ δ ∧
      SurfaceIsotopicRel (solution u).val.toContinuousMap (Homeomorph.refl Y).toContinuousMap P ∧
      ‖u.val - (t:ℂ) • η‖ ≤ t*ε

/-- A genuine extremal normalized marked sphere solution is infinitesimally
extremal if the infinitesimal kernel is integrable to first order.
The relative coefficient and marking steps are now theorems. -/
theorem sphere_infinitesimal_minimum {P : Set Y} (hp : P.Finite) (μ : Disk)
    (minimum : ∀ ω : Disk,
      SurfaceIsotopicRel (solution ω).val.toContinuousMap (solution μ).val.toContinuousMap P →
        ‖μ.val‖ ≤ ‖ω.val‖)
    (triv : SphereTrivialDirections P) :
    ∀ ν : Coeff, (∀ q : Surface.SphereQuadratic.Q P, sphereTest ν q = sphereTest μ.val q) →
      ‖μ.val‖ ≤ ‖ν‖ := by
  intro ν e
  by_contra! bad
  let k := ‖μ.val‖
  let l := ‖ν‖
  have kp : 0 < k := (norm_nonneg ν).trans_lt bad
  have kt : k < 1 := mem_ball_zero_iff.mp μ.property
  have hkk : 0 < 1-k^2 := by nlinarith
  let ε := (k-l)/2
  let δ := min (1/4) ((1-k^2)*k*(k-l)/18)
  have ep : 0 < ε := by dsimp [ε,k,l]; linarith
  have dp : 0 < δ := by
    dsimp [δ]
    apply lt_min (by norm_num)
    positivity
  have hz : ∀ q : Surface.SphereQuadratic.Q P, sphereTest (μ.val-ν) q = 0 := by
    intro q
    have h := sphereTest_μ_add hp (μ.val-ν) ν q
    rw [sub_add_cancel,e] at h
    linarith
  obtain ⟨t,u,tp,td,iso,err⟩ := triv (μ.val-ν) hz ε δ ep dp
  have t₁ : t ≤ 1/4 := td.trans (min_le_left _ _)
  have t₂ : 9*t ≤ (1-k^2)*k*(k-l)/2 := by
    have h := td.trans (min_le_right _ _)
    linarith
  obtain ⟨ω,small,he⟩ := sphere_relative_decrease μ u ν bad tp t₁ t₂
    (by simpa [ε,k,l,mul_div_assoc] using err)
  have inv := SurfaceIsotopicRel.inverse_marking (a := Homeomorph.refl Y) iso
    (by simp : (Homeomorph.refl Y) '' P = P)
  have marked := inv.postcomp (solution μ).val
  have marked' : SurfaceIsotopicRel (solution ω).val.toContinuousMap
      (solution μ).val.toContinuousMap P := by
    rw [he]
    simpa using marked
  exact small.not_ge (minimum ω marked')

/-- Teichmüller form of the extremal sphere coefficient. Only the actual
minimum and integration of the marked-trivial directions remain inputs. -/
theorem sphere_phase_of_marked_minimum {P : Set Y} (hp : P.Finite) (μ : Disk)
    (positive : 0 < ‖μ.val‖)
    (minimum : ∀ ω : Disk,
      SurfaceIsotopicRel (solution ω).val.toContinuousMap (solution μ).val.toContinuousMap P →
        ‖μ.val‖ ≤ ‖ω.val‖)
    (triv : SphereTrivialDirections P) :
    ∃ q : Surface.SphereQuadratic.Q P, Surface.SphereQuadratic.dhNorm q = 1 ∧
      ∀ᵐ z : ℂ, μ.val z = (‖μ.val‖:ℂ) * Surface.SphereQuadratic.phase
        (Surface.SphereQuadratic.coeff q z) :=
  sphere_phase_of_infinitesimal_minimum hp μ.val positive
    (sphere_infinitesimal_minimum hp μ minimum triv)


end Teichmuller.Gardiner
end
