/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeylFactor
public import Foundations.Quasiconformal.Weyl.SobolevApprox

@[expose] public section
/-! # Testing a weak solution against the derivative of a change of variables

When f has only weak partial derivatives we approximate f on the compact
support of the pulled back test. The other map g has a.e. classical
derivatives. In particular no chain rule for weak inverses is required.
-/
open Complex Set Filter Topology MeasureTheory
noncomputable section
namespace Surface.Weyl

variable {D s : Set ℂ} {f g v h : ℂ → ℂ}

private theorem mul_l2 (cs : IsCompact s) (c : ContinuousOn v s)
    (h2 : MemLp h 2 (volume.restrict s)) :
    MemLp (fun z => v z * h z) 2 (volume.restrict s) := by
  obtain ⟨M,bd⟩ := cs.exists_bound_of_continuousOn c
  have t : MemLp v ⊤ (volume.restrict s) := memLp_top_of_bound (c.aestronglyMeasurable cs.measurableSet) M
    ((ae_restrict_mem cs.measurableSet).mono bd)
  exact t.mul h2

private theorem mul_l1 (cs : IsCompact s) (c : ContinuousOn v s)
    (h1 : IntegrableOn h s) :
    IntegrableOn (fun z => v z * h z) s := by
  obtain ⟨M,bd⟩ := cs.exists_bound_of_continuousOn c
  exact Integrable.bdd_mul h1 (c.aestronglyMeasurable cs.measurableSet)
    ((ae_restrict_mem cs.measurableSet).mono bd)

private theorem lim_prod (cs : IsCompact s) (c : ContinuousOn f s)
    (h1 : IntegrableOn h s) {u : ℕ → ℂ → ℂ} (sm : ∀ n, ContDiff ℝ 1 (u n))
    (lm : TendstoUniformlyOn u f atTop s) :
    Tendsto (fun n => ∫ z in s, u n z * h z) atTop (𝓝 (∫ z in s, f z * h z)) := by
  obtain ⟨M,bd⟩ := cs.exists_bound_of_continuousOn c
  apply tendsto_integral_filter_of_dominated_convergence (fun z => (M+1)*‖h z‖)
  · exact Eventually.of_forall fun n =>
      (mul_l1 cs (sm n).continuous.continuousOn h1).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp lm 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem cs.measurableSet] with z hz
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith [bd z hz,hn z hz,show ‖u n z‖ ≤ dist (f z) (u n z) + ‖f z‖ by simpa [dist_comm (u n z)] using dist_triangle (u n z) (f z) 0]
  · exact h1.norm.const_mul _
  · exact (ae_restrict_mem cs.measurableSet).mono fun _ hz =>
      (lm.tendsto_at hz).mul tendsto_const_nhds

private def pair (g v : ℂ → ℂ) (z : ℂ) := wedge (fderiv ℝ g z) (fderiv ℝ v z)

private theorem pair_int (op : IsOpen D) (hg : Admissible D g)
    (hv : Admissible D v) (cp : IsCompact s) (sub : s ⊆ D) :
    IntegrableOn (pair g v) s := by
  have a := (hg.memLp op cp sub norm_one).integrable_mul (hv.memLp op cp sub norm_I)
  have b := (hg.memLp op cp sub norm_I).integrable_mul (hv.memLp op cp sub norm_one)
  exact a.sub b

private theorem product (op : IsOpen D) (hg : Admissible D g)
    (hv : Admissible D v) (cp : HasCompactSupport v) (sub : tsupport v ⊆ D)
    {u : ℂ → ℂ} (sm : ContDiff ℝ 1 u) :
    (∫ z in tsupport v, u z * pair g v z) =
      (∫ z in tsupport v, fderiv ℝ u z 1 * (v z * fderiv ℝ g z I)) -
      (∫ z in tsupport v, fderiv ℝ u z I * (v z * fderiv ℝ g z 1)) := by
  let p := fun z => u z * v z
  have pc : tsupport p ⊆ tsupport v := tsupport_mul_subset_right
  have c : HasCompactSupport p := cp.isCompact.of_isClosed_subset (isClosed_tsupport _) pc
  have hu := Admissible.smooth op sm
  have he := hg.integral_wedge op (hu.mul op hv) c (pc.trans sub)
  change (∫ z in D, pair g p z) = 0 at he
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero op.measurableSet sub
    (fun z hz => by simp [pair,wedge,fderiv_of_notMem_tsupport ℝ (fun h => hz.2 (pc h))])] at he
  have e := hv.1.mono sub
  have a := (hu.memLp op cp sub norm_one).integrable_mul (mul_l2 cp e (hg.memLp op cp sub norm_I))
  have b := (hu.memLp op cp sub norm_I).integrable_mul (mul_l2 cp e (hg.memLp op cp sub norm_one))
  have l := mul_l1 cp sm.continuous.continuousOn (pair_int op hg hv cp sub)
  erw [← sub_eq_zero,← integral_sub a b,← integral_sub l (a.sub b),← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem cp.isCompact.measurableSet,
    ae_restrict_of_ae hv.2.1] with z hz dv
  rw [show pair g p z = wedge (fderiv ℝ g z) (fderiv ℝ (u*v) z) from rfl,
      fderiv_mul (sm.differentiable one_ne_zero z) (dv (sub hz))]
  simp [pair,wedge,smul_eq_mul]
  ring

variable {X Y : ℂ → ℂ}

/-- Uniform approximation of the values and weak L² approximation of the partials
suffice to pass Stokes' identity to a nonsmooth function. -/
theorem weak_product (op : IsOpen D) (hg : Admissible D g) (cf : ContinuousOn f D)
    (hv : Admissible D v) (cp : HasCompactSupport v) (sub : tsupport v ⊆ D)
    (cancel : ∀ᵐ z, z ∈ D → fderiv ℝ g z 1 * Y z - fderiv ℝ g z I * X z = 0)
    (ap : ∃ u : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ 1 (u n)) ∧ TendstoUniformlyOn u f atTop (tsupport v) ∧
      (∀ h : ℂ → ℂ, MemLp h 2 (volume.restrict (tsupport v)) →
        Tendsto (fun n => ∫ z in tsupport v, fderiv ℝ (u n) z 1 * h z)
          atTop (𝓝 (∫ z in tsupport v, X z * h z))) ∧
      (∀ h : ℂ → ℂ, MemLp h 2 (volume.restrict (tsupport v)) →
        Tendsto (fun n => ∫ z in tsupport v, fderiv ℝ (u n) z I * h z)
          atTop (𝓝 (∫ z in tsupport v, Y z * h z)))) :
    (∫ z in D, f z * wedge (fderiv ℝ g z) (fderiv ℝ v z)) = 0 := by
  obtain ⟨u,sm,lm,dx,dy⟩ := ap
  have lhs := lim_prod cp (cf.mono sub) (pair_int op hg hv cp sub) sm lm
  have rhs := (dx _ (mul_l2 cp (hv.1.mono sub) (hg.memLp op cp sub norm_I))).sub
    (dy _ (mul_l2 cp (hv.1.mono sub) (hg.memLp op cp sub norm_one)))
  have h := tendsto_nhds_unique_of_eventuallyEq lhs rhs
    (Eventually.of_forall fun n => product op hg hv cp sub (sm n))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero op.measurableSet sub
    (fun z hz => by simp [wedge,fderiv_of_notMem_tsupport ℝ hz.2])]
  refine h.trans (sub_eq_zero.mpr ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem cp.isCompact.measurableSet,ae_restrict_of_ae cancel]
    with z hz eq
  linear_combination -v z * eq (sub hz)


private theorem tests_of_cancel (op : IsOpen D) (hg : Admissible D g)
    (inj : InjOn g D) (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (φ : ℂ → ℂ) (hp : ContDiff ℝ 1 φ) (cp : HasCompactSupport φ)
    (sub : tsupport φ ⊆ g '' D)
    (weak : ∀ v : ℂ → ℂ, Admissible D v → HasCompactSupport v → tsupport v ⊆ D →
      (∫ z in D, f z * wedge (fderiv ℝ g z) (fderiv ℝ v z)) = 0) :
    (∫ z in D, f z * barD φ (g z) * jac (fderiv ℝ g z)) = 0 := by
  let v := D.indicator (φ ∘ g)
  have h : HasCompactSupport v ∧ tsupport v ⊆ D := by
    simpa only [one_mul,Function.comp_def,v] using
      compact_test op hg.1 inj og cp sub (fun _ => (1 : ℂ))
  have eq : EqOn v (φ ∘ g) D := fun _ h => indicator_of_mem h _
  have hv : Admissible D v := (hg.comp op hp).congr op eq
  calc
    _ = ∫ z in D, I * (f z * wedge (fderiv ℝ g z) (fderiv ℝ v z)) := by
      apply integral_congr_ae
      apply (ae_restrict_iff' op.measurableSet).mpr
      filter_upwards [hg.2.1] with z hz zd
      have e : v =ᶠ[𝓝 z] φ ∘ g := (op.eventually_mem zd).mono fun _ x => eq x
      rw [e.fderiv_eq, mul_left_comm I, wedge_test (hz zd) (hp.differentiable one_ne_zero _),
        mul_assoc]
    _ = 0 := by rw [integral_const_mul,weak v hv h.1 h.2,mul_zero]

open Beltrami
theorem weak_cancel {L : ℂ →L[ℝ] ℂ} {x y μ : ℂ}
    (h : dbar L = μ * dz L) (e : (x + I * y)/2 = μ * ((x - I * y)/2)) :
    L 1 * y - L I * x = 0 := by
  have eq : I * (L 1 * y - L I * x) =
      2 * (dz L * ((x + I * y)/2) - dbar L * ((x - I * y)/2)) := by
    unfold dz dbar
    ring
  rw [e,h] at eq
  exact (mul_eq_zero.mp (eq.trans (by ring))).resolve_left I_ne_zero


/-- A weak solution factors holomorphically through a homeomorphic
solution. No assumption of pointwise differentiability of f is used. -/
theorem Sobolev.factor (op : IsOpen D) (hf : Sobolev D f X Y) (cf : ContinuousOn f D)
    (hg : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    {w : ℂ → ℂ} (comp : EqOn (w ∘ g) f D) {μ : ℂ → ℂ}
    (eq : ∀ᵐ z, z ∈ D → ‖μ z‖ < 1 ∧
      (X z + I * Y z)/2 = μ z * ((X z - I * Y z)/2) ∧
      dbar (fderiv ℝ g z) = μ z * dz (fderiv ℝ g z)) :
    ∀ z ∈ D, DifferentiableAt ℂ w (g z) := by
  apply transfer op cf hg.1 inj og comp (hg.jac_integrable op)
  · exact eq.mono fun _ h hz => (jac_control (h hz).1 (h hz).2.2).1
  · exact eq.mono fun _ h hz => (jac_control (h hz).1 (h hz).2.2).2
  · exact hg.ibp op
  · intro φ hp cp sub
    have h := tests_of_cancel (f := fun _ => 1) op hg inj og φ hp cp sub (by
      intro v hv cv sv
      simpa only [one_mul] using hg.integral_wedge op hv cv sv)
    simpa only [one_mul] using h
  · intro φ hp cp sub
    apply tests_of_cancel op hg inj og φ hp cp sub
    intro v hv cv sv
    exact weak_product op hg cf hv cv sv
      (eq.mono fun _ h hz => weak_cancel (h hz).2.2 (h hz).2.1)
      (hf.approx op cf cv.isCompact sv)

end Surface.Weyl
end
