/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.WeakDisks
public import Foundations.Quasiconformal.BeltramiEquation

@[expose] public section
/-! # Uniformly bounded pointwise holomorphic representatives in planar L∞ -/
open Set Metric Filter Topology MeasureTheory
noncomputable section
namespace Surface.Beltrami

private theorem slope_disk {g : ℂ → Coeff} {f : ℂ → ℂ → ℂ} {R : ℝ}
    (pos : 0 < R) (rep : ∀ t ∈ ball (0:ℂ) R, ∀ᵐ z, g t z = f t z)
    (hol : ∀ᵐ z, DifferentiableOn ℂ (fun t => f t z) (ball 0 R) ∧ ∀ t, ‖f t z‖ ≤ 1) :
    DifferentiableAt ℂ g 0 := by
  let q (t : ℂ) := t⁻¹ • (g t - g 0)
  let C := (2 / R + 2 / R) / R
  have close (t : ℂ) (ht : t ∈ ball 0 R) (nt : t ≠ 0) :
      ∀ᵐ z, dist (q t z) (deriv (fun t => f t z) 0) ≤ C * ‖t‖ := by
    filter_upwards [rep t ht,rep 0 (mem_ball_self pos),hol,Lp.coeFn_sub (g t) (g 0),
      Lp.coeFn_smul t⁻¹ (g t - g 0)] with z ht' h0 h es em
    unfold q
    rw [em,Pi.smul_apply,es,Pi.sub_apply,ht',h0]
    exact WeakDisks.slope_estimate pos h.1 h.2 ht nt
  have cauchy : Cauchy (map q (𝓝[≠] (0 : ℂ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    have a : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), C * ‖t‖ < ε / 2 :=
      ((continuous_const.mul continuous_norm).continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos hε : C * ‖(0 : ℂ)‖ < ε / 2))).filter_mono
          nhdsWithin_le_nhds
    let s := {t : ℂ | C * ‖t‖ < ε / 2 ∧ t ∈ ball 0 R ∧ t ≠ 0}
    have hs : s ∈ 𝓝[≠] (0 : ℂ) :=
      a.and (Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ pos)) self_mem_nhdsWithin)
    refine ⟨q '' s, image_mem_map hs,?_⟩
    rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound_top
      (show 0 ≤ C * ‖t‖ + C * ‖u‖ by unfold C; positivity) ?_) (by linarith [ht.1,hu.1])
    filter_upwards [close t ht.2.1 ht.2.2,close u hu.2.1 hu.2.2,Lp.coeFn_sub (q t) (q u)]
      with z h k e
    rw [e,Pi.sub_apply,← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans (add_le_add h k)
  obtain ⟨d,hd⟩ := cauchy_map_iff_exists_tendsto.mp cauchy
  have h : HasDerivAt g d 0 := hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa only [zero_add] using hd)
  exact h.differentiableAt

theorem family_of_representatives {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E} {m : E → Disk} {f : E → ℂ → ℂ} {U : Set E} (op : IsOpen U) (ht : t ∈ U)
    (rep : ∀ x ∈ U, ∀ᵐ z, (m x).val z = f x z)
    (hol : ∀ᵐ z, (∀ x ∈ U, DifferentiableAt ℂ (fun t => f t z) x) ∧ ∀ x, ‖f x z‖ ≤ 1) :
    Family t m := by
  let D : Set (Coeff →L[ℂ] ℂ) := {L | ‖L‖ ≤ 1}
  have nd : WeakDisks.Norming D := by
    refine ⟨fun _ h => h,?_⟩
    intro a c _ k
    obtain ⟨L,b,e⟩ := exists_dual_vector'' ℂ a
    simpa [e] using k L b
  filter_upwards [op.eventually_mem ht] with x hx
  apply WeakDisks.differentiableAt nd (fun a => (mem_ball_zero_iff.mp (m a).property).le) op _ hx
  intro y v w hw L _
  let l := fun z : ℂ => y + (z+w) • v
  have cl : Continuous l := by unfold l; fun_prop
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (op.preimage cl) 0 (by simpa [l] using hw)
  have d := slope_disk (g := fun z => (m (l z)).val) (f := fun z => f (l z)) hr
    (fun _ hz => rep _ (sub hz)) (hol.mono fun z h =>
      ⟨fun a ha => ((h.1 _ (sub ha)).comp a (show DifferentiableAt ℂ l a by unfold l; fun_prop)).differentiableWithinAt,
       fun a => h.2 _⟩)
  have a := L.differentiableAt.comp 0 d
  exact (differentiableAt_iff_comp_add_const (a := w) (b := w) (f := fun z : ℂ =>
    L ((m (y + z • v)).val))).mpr (by rw [sub_self]; exact a)

end Surface.Beltrami
end
