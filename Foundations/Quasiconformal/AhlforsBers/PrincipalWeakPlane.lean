/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SobolevStokes
public import Foundations.Quasiconformal.AhlforsBers.PrincipalWeak

@[expose] public section
/-! # Sobolev estimates for the principal solution. -/
open MeasureTheory Set Filter Topology Complex Metric
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem localL2_continuous (h : ℂ → ℂ) (hc : Continuous h) : LocalL2 univ h := by
  intro s hs sub
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable.restrict).mpr
    ((hc.continuousOn.norm.pow 2).integrableOn_compact hs)

theorem localL2_memLp {h : ℂ → ℂ} (hh : MemLp h 2 volume) :
    LocalL2 univ h := fun s _ _ => hh.restrict s

theorem localL2_add {f g : ℂ → ℂ} (hf : LocalL2 univ f) (hg : LocalL2 univ g) :
    LocalL2 univ (fun z => f z + g z) := fun s hs sub => (hf s hs sub).add (hg s hs sub)

theorem localL2_sub {f g : ℂ → ℂ} (hf : LocalL2 univ f) (hg : LocalL2 univ g) :
    LocalL2 univ (fun z => f z - g z) := fun s hs sub => (hf s hs sub).sub (hg s hs sub)

theorem localL2_const_mul {f : ℂ → ℂ} (hf : LocalL2 univ f) (a : ℂ) :
    LocalL2 univ (fun z => a * f z) := fun s hs sub => (hf s hs sub).const_mul a

theorem localL2_test_integrable {f φ : ℂ → ℂ} (hf : LocalL2 univ f)
    (hc : Continuous φ) (cp : HasCompactSupport φ) :
    Integrable (fun z => f z * φ z) := by
  let s := tsupport φ
  have hφ : MemLp φ 2 volume := hc.memLp_of_hasCompactSupport cp
  have hi : IntegrableOn (fun z => f z * φ z) s :=
    (hf s cp.isCompact (subset_univ _)).integrable_mul
      (hφ.restrict s)
  apply ((integrable_indicator_iff cp.isCompact.measurableSet).mpr hi).congr
  exact Eventually.of_forall fun z => by
    change (tsupport φ).indicator (fun z => f z * φ z) z = f z * φ z
    by_cases hz : z ∈ tsupport φ
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport hz,mul_zero]

theorem weakPartial_add {f g X Y : ℂ → ℂ} {a : ℂ}
    (hf : LocalL2 univ f) (hg : LocalL2 univ g)
    (hX : LocalL2 univ X) (hY : LocalL2 univ Y)
    (wf : IsWeakPartial univ f a X) (wg : IsWeakPartial univ g a Y) :
    IsWeakPartial univ (fun z => f z+g z) a (fun z => X z+Y z) := by
  intro φ sm cp sub
  have c : Continuous (fun z => fderiv ℝ φ z a) :=
    (sm.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have d := cp.fderiv_apply ℝ a
  have i := localL2_test_integrable hf c d
  have j := localL2_test_integrable hg c d
  have ix := localL2_test_integrable hX sm.continuous cp
  have iy := localL2_test_integrable hY sm.continuous cp
  have e := wf φ sm cp sub
  have e' := wg φ sm cp sub
  simp only [Measure.restrict_univ] at e e' ⊢
  simp_rw [add_mul]
  rw [integral_add i j,integral_add ix iy,e,e']
  ring

def principalPlane (f : PlaneLp 2) (z : ℂ) : ℂ := z + cauchyPotential f z

theorem principalPlane_sobolev {p q : ℝ} (hpq : p.HolderConjugate q) (q2 : q < 2)
    (f : PlaneLp 2) (hf : MemLp f (ENNReal.ofReal p) volume) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0) :
    Sobolev univ (principalPlane f)
      (fun z => 1 + (beurlingL2 f z + f z))
      (fun z => I + I * (beurlingL2 f z - f z)) := by
  have cv := cauchyPotential_continuous hpq q2 hf R hs
  have cb := localL2_memLp (Lp.memLp (beurlingL2 f))
  have cf := localL2_memLp (Lp.memLp f)
  have cx := localL2_add cb cf
  have cy := localL2_const_mul (localL2_sub cb cf) I
  have cu := localL2_continuous _ cv
  have ci := localL2_continuous (id : ℂ → ℂ) continuous_id
  have c1 := localL2_continuous (fun _ => (1:ℂ)) continuous_const
  have cI := localL2_continuous (fun _ => I) continuous_const
  have wi := (Admissible.smooth isOpen_univ (contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ))).sobolev isOpen_univ
  have wx : IsWeakPartial univ id 1 (fun _ => (1:ℂ)) := by simpa only [fderiv_id,ContinuousLinearMap.id_apply] using wi.weakX
  have wy : IsWeakPartial univ id I (fun _ => I) := by simpa only [fderiv_id,ContinuousLinearMap.id_apply] using wi.weakY
  exact ⟨localL2_add ci cu,localL2_add c1 cx,localL2_add cI cy,
    weakPartial_add ci cu c1 cx wx (cauchyPotential_partial_x hpq q2 f hf R hs),
    weakPartial_add ci cu cI cy wy (cauchyPotential_partial_y hpq q2 f hf R hs)⟩

theorem localizedDensity_eq_ae (R : ℝ) (μ : Coeff) (small : ‖μ‖ < 1) :
    ∀ᵐ z : ℂ, localizedDensity beurlingL2 R μ z =
      diskCoeff R μ z * (1 + beurlingL2 (localizedDensity beurlingL2 R μ) z) := by
  have h : ‖diskCoeff R μ‖ * ‖beurlingL2‖ < 1 := by
    calc
      _ ≤ ‖diskCoeff R μ‖ * 1 := mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg _)
      _ = ‖diskCoeff R μ‖ := mul_one _
      _ < 1 := (diskCoeff_norm R μ).trans_lt small
  let f := localizedDensity beurlingL2 R μ
  have eq : f = multiplication 2 (diskCoeff R μ) (beurlingL2 f) + diskForcing 2 R μ :=
    density_equation beurlingL2 (diskCoeff R μ) (diskForcing 2 R μ) h
  filter_upwards [multiplication_ae 2 (diskCoeff R μ) (beurlingL2 f),
    Lp.coeFn_add (multiplication 2 (diskCoeff R μ) (beurlingL2 f)) (diskForcing 2 R μ),
    diskForcing_ae 2 R μ,diskForcing_ae ⊤ R μ] with z e a b c
  have hz := congrArg (fun x : PlaneLp 2 => x z) eq
  change diskCoeff R μ z = _ at c
  change f z = diskCoeff R μ z * (1+beurlingL2 f z)
  rw [hz,a,Pi.add_apply,e,b,← c]
  ring

variable {θ : ℝ} [Fact (1 ≤ ENNReal.ofReal (interpP θ))]

theorem localizedDensity_two_memLp (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ : Coeff)
    (small : ‖μ‖ < 1) (contract : ‖μ‖ * ‖beurlingLp hθ‖ < 1) :
    MemLp (localizedDensity beurlingL2 R μ) (ENNReal.ofReal (interpP θ)) volume :=
  (Lp.memLp (localizedDensity (beurlingLp hθ) R μ)).ae_eq (localizedDensity_agrees_two hθ R μ contract small)

end Quasiconformal.AhlforsBers
end
