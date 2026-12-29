/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeylJacobian
public import Foundations.Quasiconformal.Weyl.WeylTransfer
public import Foundations.Quasiconformal.Weyl.CompactTest
public import Foundations.Quasiconformal.Weyl.WeakParts

@[expose] public section
/-! # Factorization for two weakly differentiable plane maps

All integrations take place on the common source. The skew product of
the two differentials vanishes there. Applying Stokes to the pullback
of a test function and to its product with the numerator yields two
identities for the same positive Jacobian measure.
-/
open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Surface.Weyl
open Beltrami

variable {D : Set ℂ} {f g v w : ℂ → ℂ}

/-- Local integrability of the real Jacobian using only two L² bounds. -/
theorem Admissible.jac_integrable (op : IsOpen D) (hg : Admissible D g) :
    LocallyIntegrableOn (fun z => jac (fderiv ℝ g z)) D := by
  rw [locallyIntegrableOn_iff op.isLocallyClosed]
  intro s sub cp
  have a := hg.memLp op cp sub (norm_one (α := ℂ))
  have b := hg.memLp op cp sub norm_I
  exact (a.star.integrable_mul b).im

private theorem integrable_cross (op : IsOpen D) (hg : Admissible D g)
    (hv : Admissible D v) (cv : HasCompactSupport v) (sv : tsupport v ⊆ D)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    IntegrableOn (fun z => fderiv ℝ g z a * fderiv ℝ v z b) D := by
  have sub : Function.support (fun z => fderiv ℝ g z a * fderiv ℝ v z b) ⊆ tsupport v := by
    intro z hz
    by_contra h
    exact hz (by simp [fderiv_of_notMem_tsupport ℝ h])
  exact ((integrableOn_iff_integrable_of_support_subset sub).mp
    ((hg.memLp op cv sv ha).integrable_mul (hv.memLp op cv sv hb))).integrableOn

theorem Admissible.integral_wedge (op : IsOpen D) (hg : Admissible D g)
    (hv : Admissible D v) (cv : HasCompactSupport v) (sv : tsupport v ⊆ D) :
    (∫ z in D, wedge (fderiv ℝ g z) (fderiv ℝ v z)) = 0 := by
  unfold wedge
  rw [integral_sub (integrable_cross op hg hv cv sv norm_one norm_I)
    (integrable_cross op hg hv cv sv norm_I norm_one),hg.stokes op hv cv sv,sub_self]

theorem test_identity (op : IsOpen D) (hf : Admissible D f)
    (hg : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (cancel : ∀ᵐ z, z ∈ D → wedge (fderiv ℝ g z) (fderiv ℝ f z) = 0)
    (φ : ℂ → ℂ) (hp : ContDiff ℝ 1 φ) (cp : HasCompactSupport φ)
    (sub : tsupport φ ⊆ g '' D) :
    (∫ z in D, f z * barD φ (g z) * jac (fderiv ℝ g z)) = 0 := by
  let u := fun z => f z * (φ ∘ g) z
  let v := D.indicator u
  obtain ⟨cv,sv⟩ := compact_test op hg.1 inj og cp sub f
  have e : EqOn v u D := fun z hz => indicator_of_mem hz u
  have hv : Admissible D v := (hf.mul op (hg.comp op hp)).congr op e
  calc
    _ = ∫ z in D, I * wedge (fderiv ℝ g z) (fderiv ℝ v z) := by
      apply integral_congr_ae
      apply (ae_restrict_iff' op.measurableSet).mpr
      filter_upwards [hf.2.1,hg.2.1,cancel] with z df dg h hz
      have hder : fderiv ℝ v z = fderiv ℝ u z :=
        (show v =ᶠ[𝓝 z] u from (op.eventually_mem hz).mono (fun _ h => e h)).fderiv_eq
      rw [hder]
      exact (wedge_product (df hz) (dg hz) (hp.differentiable one_ne_zero _) (h hz)).symm
    _ = 0 := by rw [integral_const_mul,hg.integral_wedge op hv cv sv,mul_zero]

/-- The first map need not be open or injective. It suffices to have
finite local difference energy and the same a.e. Beltrami equation. -/
theorem factor (op : IsOpen D) (hf : Admissible D f)
    (hg : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (comp : EqOn (w ∘ g) f D) {μ : ℂ → ℂ}
    (eq : ∀ᵐ z, z ∈ D → ‖μ z‖ < 1 ∧
      dbar (fderiv ℝ f z) = μ z * dz (fderiv ℝ f z) ∧
      dbar (fderiv ℝ g z) = μ z * dz (fderiv ℝ g z)) :
    ∀ z ∈ D, DifferentiableAt ℂ w (g z) := by
  apply transfer op hf.1 hg.1 inj og comp (hg.jac_integrable op)
  · exact eq.mono fun _ h hz => (jac_control (h hz).1 (h hz).2.2).1
  · exact eq.mono fun _ h hz => (jac_control (h hz).1 (h hz).2.2).2
  · exact hg.ibp op
  · intro φ hp cp sub
    have hc : Admissible D (fun _ => (1:ℂ)) := Admissible.smooth op contDiff_const
    have h := test_identity op hc hg inj og (Eventually.of_forall fun _ _ => by
      simp [wedge]) φ hp cp sub
    simpa only [one_mul] using h
  · exact test_identity op hf hg inj og
      (eq.mono fun _ h hz => wedge_eq_zero (h hz).2.2 (h hz).2.1)

end Surface.Weyl
end
