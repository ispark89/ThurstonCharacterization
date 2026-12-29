/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Orientation

@[expose] public section
/-! # Lifting an oriented change of target coordinates through a power map -/
open Topology Filter Set Metric
namespace Thurston
noncomputable section

/-- Moving the centre of small circles transports the local orientation test. -/
theorem nearby_compare (e : OpenPartialHomeomorph ℂ ℂ) (h0 : 0 ∈ e.source) :
    ∀ᶠ x in 𝓝 (0 : ℂ), SameOrientation x (fun z => e (z - x)) e := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds h0)
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with x hx
  let a : unitInterval → ℂ := fun t => (t.val : ℂ) * x
  have ha : Continuous a := by unfold a; fun_prop
  have bound (t : unitInterval) : ‖a t‖ < r/2 := by
    rw [mem_ball, dist_zero_right] at hx
    unfold a
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hx
  have hin (t : unitInterval) : a t ∈ e.source := hball (mem_ball_zero_iff.mpr
    ((bound t).trans (half_lt_self hr)))
  let D := ball x (r/2) \ {x}
  have hplus (t : unitInterval) (y : ↥D) : a t + (y.val - x) ∈ e.source := by
    apply hball
    rw [mem_ball_zero_iff]
    have hy := y.property.1
    rw [mem_ball, dist_eq_norm] at hy
    exact lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add (bound t) hy).trans_eq (add_halves r))
  let H : ContinuousMap (unitInterval × ↥D) ℂ :=
    ⟨fun p => e (a p.1 + (p.2.val - x)) - e (a p.1),
      (e.continuousOn.comp_continuous ((ha.comp continuous_fst).add
        ((continuous_subtypeVal.comp continuous_snd).sub continuous_const))
        (fun p => hplus p.1 p.2)).sub
        (e.continuousOn.comp_continuous (ha.comp continuous_fst) (fun p => hin p.1))⟩
  apply SameOrientation.of_homotopy isOpen_ball (mem_ball_self (half_pos hr)) H
  · intro t y
    apply sub_ne_zero.mpr
    intro eq
    have h' := e.injOn (hplus t y) (hin t) eq
    exact y.property.2 (sub_eq_zero.mp (add_left_cancel (h'.trans (add_zero _).symm)))
  · intro y
    change e (a 0 + (y.val - x)) - e (a 0) = e (y.val - x) - e (x - x)
    simp [a]
  · intro y
    change e (a 1 + (y.val - x)) - e (a 1) = e y - e x
    simp [a]

theorem nearby_orientation_iff (e : OpenPartialHomeomorph ℂ ℂ) (h0 : 0 ∈ e.source) :
    ∀ᶠ x in 𝓝 (0 : ℂ), SameOrientation 0 id e ↔ SameOrientation x id e := by
  filter_upwards [nearby_compare e h0] with x cmp
  constructor
  · intro h
    let T : ℂ → ℂ := fun z => z - x
    have hT : SameOrientation x id (e ∘ T) := by
      have eq : T x = 0 := sub_self _
      obtain ⟨L, hL⟩ := h.precomp eq (Eventually.of_forall fun _ => by unfold T; fun_prop)
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_ne_zero.mpr hy)
      refine ⟨L, ?_⟩
      filter_upwards [hL] with y hy
      exact ⟨hy.1, by simpa only [Function.comp_apply, id_eq, T, sub_self, sub_zero] using hy.2⟩
    exact hT.trans cmp
  · intro h
    have tr := h.trans cmp.symm
    let J : ℂ → ℂ := fun w => w + x
    have eq : J 0 = x := zero_add _
    obtain ⟨L, hL⟩ := tr.precomp eq (Eventually.of_forall fun _ => by unfold J; fun_prop)
      (by filter_upwards [self_mem_nhdsWithin] with y hy
          exact fun he => hy (add_right_cancel (he.trans eq.symm)))
    refine ⟨L, ?_⟩
    filter_upwards [hL] with y hy
    exact ⟨hy.1, by simpa only [Function.comp_apply, id_eq, J, add_sub_cancel_right,
      add_sub_add_right_eq_sub] using hy.2⟩

theorem nearby_orientation (e : OpenPartialHomeomorph ℂ ℂ) (h0 : 0 ∈ e.source)
    (h : SameOrientation 0 id e) :
    ∀ᶠ x in 𝓝 (0 : ℂ), SameOrientation x id e :=
  (nearby_orientation_iff e h0).mono fun _ he => he.mp h

/-- Package continuous local inverses, shrinking both neighborhoods together. -/
private theorem local_equiv {f g : ℂ → ℂ} (fz : f 0 = 0)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z ∧ g (f z) = z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt g z ∧ f (g z) = z) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ ⇑e = f := by
  obtain ⟨A, hA, oa, a⟩ := _root_.mem_nhds_iff.mp hf
  obtain ⟨B, hB, ob, b⟩ := _root_.mem_nhds_iff.mp hg
  have ca : ContinuousOn f A := fun _ hx => (hA hx).1.continuousWithinAt
  have cb : ContinuousOn g B := fun _ hx => (hB hx).1.continuousWithinAt
  let e : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := f
      invFun := g
      source := A ∩ f ⁻¹' B
      target := B ∩ g ⁻¹' A
      map_source' := fun x hx => ⟨hx.2, show g (f x) ∈ A by rw [(hA hx.1).2]; exact hx.1⟩
      map_target' := fun x hx => ⟨hx.2, show f (g x) ∈ B by rw [(hB hx.1).2]; exact hx.1⟩
      left_inv' := fun _ hx => (hA hx.1).2
      right_inv' := fun _ hx => (hB hx.1).2
      open_source := ca.isOpen_inter_preimage oa ob
      open_target := cb.isOpen_inter_preimage ob oa
      continuousOn_toFun := ca.mono inter_subset_left
      continuousOn_invFun := cb.mono inter_subset_left }
  exact ⟨e, ⟨a, show f 0 ∈ B by rwa [fz]⟩, rfl⟩

private def root (d : ℕ) (L : ℂ → ℂ) (z : ℂ) := z * Complex.exp (L (z^d) / d)

private theorem root_props {d : ℕ} (hd : 0 < d) (h : OpenPartialHomeomorph ℂ ℂ)
    (h0 : 0 ∈ h.source) (hz : h 0 = 0) (L : ℂ → ℂ)
    (hl : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt L w ∧ w * Complex.exp (L w) = h w) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (root d L) z ∧ root d L z ^ d = h (z^d) := by
  have pow0 : (0 : ℂ)^d = 0 := zero_pow hd.ne'
  have pn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have pc : Continuous (fun z : ℂ => z^d) := continuous_id.pow d
  have pt : Tendsto (fun z : ℂ => z^d) (𝓝 0) (𝓝 0) := by
    simpa only [pow0] using pc.continuousAt (x := 0) |>.tendsto
  have hz' : root d L 0 = 0 := zero_mul _
  have hp : ∀ᶠ z in 𝓝 (0 : ℂ), root d L z ^ d = h (z^d) ∧
      (z ≠ 0 → ContinuousAt L (z^d)) := by
    filter_upwards [pt.eventually (eventually_nhdsWithin_iff.mp hl)] with z he
    by_cases hne : z = 0
    · subst z
      exact ⟨by rw [hz', pow0, hz], fun hn => (hn rfl).elim⟩
    obtain ⟨hc, eq⟩ := he (pow_ne_zero d hne)
    refine ⟨?_, fun _ => hc⟩
    unfold root
    rw [mul_pow, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ pn, eq]
  have c0 : ContinuousAt (root d L) 0 := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have cont : Tendsto (fun z : ℂ => h (z^d)) (𝓝 0) (𝓝 0) := by
      simpa only [hz, Function.comp_def] using (h.continuousAt h0).tendsto.comp pt
    filter_upwards [hp, Metric.tendsto_nhds.mp cont (ε^d) (pow_pos he d)] with z h1 h2
    rw [hz', dist_zero_right]
    rw [dist_zero_right, ← h1.1, norm_pow] at h2
    exact lt_of_not_ge fun e => (not_le_of_gt h2) (pow_le_pow_left₀ he.le e _)
  filter_upwards [hp] with z h1
  refine ⟨?_, h1.1⟩
  by_cases hn : z = 0
  · rwa [hn]
  exact continuousAt_id.mul (((h1.2 hn).comp (f := fun w => w^d)
    pc.continuousAt).div_const (d : ℂ)).cexp


/-- Lift an oriented target reparametrization h fixing 0 to a source
reparametrization e. The formula is e(z) = z exp(L(z^d)/d), where L is a
continuous logarithm of h(w)/w off zero. No regularity at zero is assumed
for L. The inverse uses the logarithm -L ∘ h⁻¹. -/
theorem rootChart {d : ℕ} (hd : 0 < d) (h : OpenPartialHomeomorph ℂ ℂ)
    (h0 : 0 ∈ h.source) (hz : h 0 = 0) (ho : SameOrientation 0 id h) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), e z ^ d = h (z^d) ∧ SameOrientation z id e) := by
  obtain ⟨L, hl⟩ := ho
  have hL : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt L w ∧ w * Complex.exp (L w) = h w := by
    filter_upwards [hl] with w hw
    exact ⟨hw.1, by simpa only [hz, id_eq, sub_zero] using hw.2.symm⟩
  let K : ℂ → ℂ := fun w => - L (h.symm w)
  have ht : (0 : ℂ) ∈ h.target := hz ▸ h.map_source h0
  have hi : h.symm 0 = 0 := by simpa only [hz] using h.left_inv h0
  have t : Tendsto h.symm (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hi] using (h.continuousAt_symm ht).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.open_target.mem_nhds ht)]
      with w hw ha
    exact fun e => hw (h.symm.injOn ha ht (Eq.trans e hi.symm))
  have hK : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContinuousAt K w ∧ w * Complex.exp (K w) = h.symm w := by
    filter_upwards [t.eventually hL, nhdsWithin_le_nhds (h.open_target.mem_nhds ht)] with w e hw
    refine ⟨(e.1.comp (f := h.symm) (h.continuousAt_symm hw)).neg, ?_⟩
    have eq := e.2.trans (h.right_inv hw)
    change w * Complex.exp (- L (h.symm w)) = _
    rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _)]
    exact eq.symm
  have hf := root_props hd h h0 hz L hL
  have hg := root_props hd h.symm ht hi K hK
  have pt : Tendsto (fun z : ℂ => z^d) (𝓝 0) (𝓝 0) := by
    have pc : Continuous (fun z : ℂ => z^d) := continuous_id.pow d
    simpa only [zero_pow hd.ne'] using pc.continuousAt (x := 0) |>.tendsto
  have fz : root d L 0 = 0 := zero_mul _
  have left : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (root d L) z ∧ root d K (root d L z) = z := by
    filter_upwards [hf, pt.eventually (h.open_source.eventually_mem h0)] with z hc hs
    refine ⟨hc.1, ?_⟩
    change root d L z * Complex.exp (K (root d L z ^ d) / d) = _
    rw [hc.2]
    simp only [K, h.left_inv hs, root, neg_div, mul_assoc, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, mul_one]
  have right : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (root d K) z ∧ root d L (root d K z) = z := by
    filter_upwards [hg] with z hc
    refine ⟨hc.1, ?_⟩
    change root d K z * Complex.exp (L (root d K z ^ d) / d) = _
    rw [hc.2]
    simp only [root, K, neg_div, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  obtain ⟨e, he, eq⟩ := local_equiv fz left right
  have ori : SameOrientation 0 id e := by
    rw [eq]
    refine ⟨fun z => L (z^d) / d, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (pt.eventually (eventually_nhdsWithin_iff.mp hL))] with z hn hh
    exact ⟨((hh (pow_ne_zero d hn)).1.comp (f := fun z => z^d)
      (continuousAt_id.pow d)).div_const _, by rw [fz, id_eq, id_eq, sub_zero, sub_zero]; rfl⟩
  refine ⟨e, he, by rw [eq, fz], ?_⟩
  filter_upwards [hf, nearby_orientation e he ori] with z h1 h2
  exact ⟨by rw [eq, h1.2], h2⟩

end
end Thurston
