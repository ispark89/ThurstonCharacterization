/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Foundations.Quasiconformal.Weyl.WeylJacobian
public import Foundations.SurfaceTopology.OrientationConj

@[expose] public section
/-! # Sign of the real Jacobian of a planar embedding

At a regular point the dominant Wirtinger term gives a logarithmic
orientation test. This test is locally constant for a homeomorphism,
including at points where the differential is zero or does not exist. -/

open Thurston Set Filter Topology Metric Complex
open scoped ComplexConjugate
noncomputable section
namespace Surface.Weyl
open Beltrami Surface.Orientation

variable {D : Set ℂ} {f : ℂ → ℂ}

private theorem linear_expansion (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L u = u * dz L + conj u * dbar L := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    L u = L (u.re • (1 : ℂ) + u.im • I) := congrArg L e
    _ = _ := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      apply Complex.ext <;> simp [dz, dbar] <;> ring

/-- For positive determinant, the displacement divided by its complex-linear
part stays in the disk with centre one and radius one. -/
private theorem orientation_of_pos {x : ℂ} {L : ℂ →L[ℝ] ℂ}
    (cf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (df : HasFDerivAt f L x)
    (hj : 0 < jac L) : SameOrientation x id f := by
  rw [jac_eq] at hj
  have h : ‖dbar L‖ < ‖dz L‖ := by nlinarith [norm_nonneg (dz L), norm_nonneg (dbar L)]
  have ha := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  let R := fun z => (f z - f x) / ((z - x) * dz L)
  refine ⟨fun z => Complex.log (dz L) + Complex.log (R z), ?_⟩
  have ev := df.isLittleO.bound (half_pos (sub_pos.mpr h))
  filter_upwards [self_mem_nhdsWithin, cf.filter_mono nhdsWithin_le_nhds,
    ev.filter_mono nhdsWithin_le_nhds] with z hz hc hb
  have hx : z - x ≠ 0 := sub_ne_zero.mpr hz
  have hn := mul_ne_zero hx ha
  have hR : ‖R z - 1‖ < 1 := by
    unfold R
    rw [div_sub_one hn, norm_div, div_lt_one (norm_pos_iff.mpr hn)]
    calc
      _ = ‖f z - f x - L (z - x) + conj (z - x) * dbar L‖ := by
          rw [linear_expansion]; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < ‖(z - x) * dz L‖ := by
          rw [norm_mul, norm_conj, norm_mul]
          nlinarith [mul_pos (sub_pos.mpr h) (norm_pos_iff.mpr hx)]
  have s : R z ∈ slitPlane := by
    rw [norm_sub_rev] at hR
    have p := (re_le_norm _).trans_lt hR
    rw [sub_re, one_re] at p
    exact mem_slitPlane_iff.mpr (.inl (by linarith))
  constructor
  · have cr : ContinuousAt R z :=
      (hc.sub continuousAt_const).div ((continuousAt_id.sub continuousAt_const).mul
        continuousAt_const) hn
    exact continuousAt_const.add (cr.clog s)
  · rw [id_eq, id_eq, Complex.exp_add, Complex.exp_log ha,
      Complex.exp_log (slitPlane_ne_zero s), ← mul_assoc]
    exact (mul_div_cancel₀ _ hn).symm

private theorem orientation_exclusive {x : ℂ} (h : SameOrientation x id f)
    (k : SameOrientation x id (conj ∘ f)) : False := by
  have c : SameOrientation x conj (conj ∘ f) := by
    obtain ⟨L,hL⟩ := h
    refine ⟨conj ∘ L, ?_⟩
    filter_upwards [hL] with y hy
    refine ⟨continuous_conj.continuousAt.comp hy.1, ?_⟩
    simpa only [Function.comp_apply, id_eq, Complex.exp_conj, map_sub, map_mul]
      using congrArg (conj : ℂ → ℂ) hy.2
  exact no_conj_orientation x (k.trans c.symm)

private theorem orientation_translate (f : ℂ → ℂ) (x y : ℂ) :
    SameOrientation (y - x) id (fun z => f (z + x)) ↔ SameOrientation y id f := by
  constructor
  · intro h
    let T := fun z : ℂ => z - x
    obtain ⟨L,hL⟩ := h.precomp (show T y = y - x from rfl)
      (Eventually.of_forall fun _ => by unfold T; fun_prop)
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          exact fun he => hz (sub_left_inj.mp he))
    refine ⟨L,?_⟩
    filter_upwards [hL] with z hz
    exact ⟨hz.1, by simpa only [Function.comp_apply, id_eq, T, sub_add_cancel,
      sub_sub_sub_cancel_right] using hz.2⟩
  · intro h
    let T := fun z : ℂ => z + x
    have eq : T (y - x) = y := sub_add_cancel _ _
    obtain ⟨L,hL⟩ := h.precomp eq (Eventually.of_forall fun _ => by unfold T; fun_prop)
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          exact fun he => hz (add_right_cancel (he.trans eq.symm)))
    refine ⟨L,?_⟩
    filter_upwards [hL] with z hz
    exact ⟨hz.1, by simpa only [Function.comp_apply, id_eq, T,
      add_sub_add_right_eq_sub] using hz.2⟩

theorem orientation_local (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (f '' s)) {x : ℂ} (hx : x ∈ D) :
    ∀ᶠ y in 𝓝 x, SameOrientation x id f ↔ SameOrientation y id f := by
  have inv : ContinuousOn (Function.invFunOn f D) (f '' D) := by
    rintro _ ⟨z,hz,rfl⟩
    apply ContinuousAt.continuousWithinAt
    refine tendsto_def.mpr fun s hs => ?_
    rw [inj.leftInvOn_invFunOn hz] at hs
    obtain ⟨V,hV,oV,zV⟩ := _root_.mem_nhds_iff.mp hs
    apply mem_of_superset ((og (oV.inter op) inter_subset_right).mem_nhds
      (show f z ∈ f '' (V ∩ D) from ⟨z,⟨zV,hz⟩,rfl⟩))
    rintro _ ⟨w,hw,rfl⟩
    rw [mem_preimage, inj.leftInvOn_invFunOn hw.2]
    exact hV hw.1
  let e : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := f
      invFun := Function.invFunOn f D
      source := D
      target := f '' D
      map_source' := fun z hz => ⟨z,hz,rfl⟩
      map_target' := fun _ hz => (Function.invFunOn_pos hz).1
      left_inv' := fun _ hz => inj.leftInvOn_invFunOn hz
      right_inv' := fun _ hz => (Function.invFunOn_pos hz).2
      open_source := op
      open_target := og op Subset.rfl
      continuousOn_toFun := cf
      continuousOn_invFun := inv }
  let g := (Homeomorph.addRight x).toOpenPartialHomeomorph.trans e
  have src : 0 ∈ g.source := ⟨trivial, show (0 : ℂ) + x ∈ D by rwa [zero_add]⟩
  have ht : Tendsto (fun y : ℂ => y - x) (𝓝 x) (𝓝 0) := by
    have ct : ContinuousAt (fun y : ℂ => y - x) x := by fun_prop
    simpa only [sub_self] using ct.tendsto
  filter_upwards [ht.eventually (nearby_orientation_iff g src)] with y hy
  rw [← orientation_translate f x x, ← orientation_translate f x y, sub_self]
  exact hy

private theorem differentiable_of_jac_ne {x : ℂ} (h : jac (fderiv ℝ f x) ≠ 0) :
    DifferentiableAt ℝ f x := by
  by_contra hd
  simp [jac, fderiv_zero_of_not_differentiableAt hd] at h

/-- A positive Jacobian gives positive orientation, which in turn
rules out a strictly negative Jacobian. -/
theorem orientation_jac {x : ℂ} (cf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    (0 < jac (fderiv ℝ f x) → SameOrientation x id f) ∧
    (SameOrientation x id f → 0 ≤ jac (fderiv ℝ f x)) := by
  refine ⟨fun h => orientation_of_pos cf (differentiable_of_jac_ne h.ne').hasFDerivAt h, ?_⟩
  intro ho
  by_contra! ny
  have dy := (differentiable_of_jac_ne ny.ne).hasFDerivAt
  have neg (L : ℂ →L[ℝ] ℂ) : jac (conjCLE.toContinuousLinearMap.comp L) = -jac L := by
    simp [jac]; ring
  exact orientation_exclusive ho (orientation_of_pos
    (cf.mono fun _ hw => continuous_conj.continuousAt.comp hw)
    (conjCLE.hasFDerivAt.comp x dy) (by rw [neg]; exact neg_pos.mpr ny))

/-- The Jacobian of an open planar embedding has constant weak sign on each
connected domain, with the totalized derivative equal to zero off the
differentiability set. -/
theorem sign_of_embedding (op : IsOpen D) (conn : IsPreconnected D)
    (cf : ContinuousOn f D) (inj : InjOn f D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (f '' s)) :
    (∀ x ∈ D, 0 ≤ jac (fderiv ℝ f x)) ∨ (∀ x ∈ D, jac (fderiv ℝ f x) ≤ 0) := by
  by_cases h : ∃ x ∈ D, 0 < jac (fderiv ℝ f x)
  · obtain ⟨x,hx,px⟩ := h
    have cont (z : ℂ) (hz : z ∈ D) : ∀ᶠ w in 𝓝 z, ContinuousAt f w :=
      (op.eventually_mem hz).mono fun _ hw => cf.continuousAt (op.mem_nhds hw)
    have ox := (orientation_jac (cont x hx)).1 px
    left
    intro y hy
    have cmp : SameOrientation x id f ↔ SameOrientation y id f :=
      conn.induction₂ (fun u v => SameOrientation u id f ↔ SameOrientation v id f)
        (fun _ hu => (orientation_local op cf inj og hu).filter_mono nhdsWithin_le_nhds)
        (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
    exact (orientation_jac (cont y hy)).2 (cmp.mp ox)
  · exact .inr fun x hx => le_of_not_gt fun hx' => h ⟨x,hx,hx'⟩

end Surface.Weyl
end
