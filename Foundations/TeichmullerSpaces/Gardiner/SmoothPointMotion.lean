/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothChain
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Small smooth point motions in a surface chart

Translate the center of a chart by a small vector, tapering the translation
to zero with a smooth bump. The Lipschitz bound controls both invertibility
and the strict Wirtinger inequality.
-/

@[expose] public section
open Set Filter Topology Metric Surface.Beltrami Complex
open scoped Manifold ContDiff NNReal
noncomputable section
namespace Teichmuller.Gardiner

private lemma positive_small_perturbation {L : ℂ →L[ℝ] ℂ} (h : ‖L‖ < 1 / 2) :
    ‖dbar (ContinuousLinearMap.id ℝ ℂ + L)‖ < ‖dz (ContinuousLinearMap.id ℝ ℂ + L)‖ := by
  have a : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm 1
  have b : ‖I * L I‖ ≤ ‖L‖ := by simpa [norm_mul] using L.le_opNorm I
  have ab : ‖dbar L‖ ≤ ‖L‖ := by
    rw [dbar, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (L 1) (I * L I)]
  have az : ‖dz L‖ ≤ ‖L‖ := by
    rw [dz, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (L 1) (I * L I)]
  have eval (w : ℂ) : (ContinuousLinearMap.id ℝ ℂ + L) w = w + L w := rfl
  have eb : dbar (ContinuousLinearMap.id ℝ ℂ + L) = dbar L := by
    simp only [dbar, eval, mul_add,
      I_mul_I]
    ring
  have ez : dz (ContinuousLinearMap.id ℝ ℂ + L) = 1 + dz L := by
    simp only [dz, eval, mul_add,
      I_mul_I]
    ring
  rw [eb, ez]
  have hz := norm_sub_norm_le (1 : ℂ) (-dz L)
  rw [norm_neg, norm_one, sub_neg_eq_add] at hz
  linarith

private theorem bump_translation {z : ℂ} (b : ContDiffBump z) :
    ∀ᶠ v : ℂ in 𝓝 0, ∃ f : ℂ ≃ₜ ℂ, (∀ w, f w = w + b w • v) ∧
      ∀ w, ContDiffAt ℝ 1 (⇑f) w ∧
        ‖dbar (fderiv ℝ (⇑f) w)‖ < ‖dz (fderiv ℝ (⇑f) w)‖ := by
  have bc : ContDiff ℝ 1 (⇑b) := b.contDiff
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport bc one_ne_zero
  have small : ∀ᶠ v : ℂ in 𝓝 0, (K : ℝ) * ‖v‖ < 1 / 2 := by
    exact (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [small] with v hv
  let g : ℂ → ℂ := fun w => b w • v
  let k : ℝ≥0 := K * ‖v‖₊
  have hl : LipschitzWith k g := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, show g p - g q = (b p - b q) • v from (sub_smul _ _ _).symm,
      norm_smul, ← dist_eq_norm]
    change dist (b p) (b q) * ‖v‖ ≤ ((K : ℝ) * ‖v‖) * dist p q
    rw [mul_right_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_right (hK.dist_le_mul _ _) (norm_nonneg _)
  let f : ℂ → ℂ := id + g
  let e := ContinuousLinearEquiv.refl ℝ ℂ
  have ha : ApproximatesLinearOn f (e : ℂ →L[ℝ] ℂ) univ k := by
    apply LipschitzOnWith.approximatesLinearOn
    have he : f - ⇑(e : ℂ →L[ℝ] ℂ) = g := by
      funext w
      change w + g w - w = g w
      abel
    rw [he]
    exact hl.lipschitzOnWith
  have hk : k < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change k < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id, inv_one, ← NNReal.coe_lt_coe, NNReal.coe_one]
    change (K : ℝ) * ‖v‖ < 1
    linarith
  refine ⟨ha.toHomeomorph f (.inr hk), fun w => rfl, ?_⟩
  intro w
  have cg : ContDiff ℝ 1 g := bc.smul contDiff_const
  refine ⟨(contDiff_id.add cg).contDiffAt, ?_⟩
  change ‖dbar (fderiv ℝ (id + g) w)‖ < ‖dz (fderiv ℝ (id + g) w)‖
  rw [fderiv_add differentiableAt_id (cg.differentiable one_ne_zero w), fderiv_id]
  exact positive_small_perturbation ((norm_fderiv_le_of_lipschitz ℝ hl).trans_lt hv)

variable {X : Type} [TopologicalSpace X] [T2Space X]

private lemma invariant_target (f : ℂ ≃ₜ ℂ) {K D : Set ℂ} (sub : K ⊆ D)
    (off : ∀ z ∉ K, f z = z) : MapsTo f D D := by
  intro z hz
  by_contra he
  have eq := f.injective (off (f z) (fun h => he (sub h)))
  exact he (eq.symm ▸ hz)

theorem transplant (c : OpenPartialHomeomorph X ℂ) (f : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (cp : IsCompact K) (sub : K ⊆ c.target) (off : ∀ z ∉ K, f z = z) :
    ∃ g : X ≃ₜ X, (∀ p ∈ c.source, g p = c.symm (f (c p))) ∧
      ∀ p ∉ c.symm '' K, g p = p := by
  classical
  let H (a : ℂ ≃ₜ ℂ) (p : X) := if p ∈ c.source then c.symm (a (c p)) else p
  have on (a : ℂ ≃ₜ ℂ) (p : X) (hp : p ∈ c.source) :
      H a p = c.symm (a (c p)) := by simp [H,hp]
  have away (a : ℂ ≃ₜ ℂ) (ha : ∀ z ∉ K, a z = z) (p : X) (hp : p ∉ c.symm '' K) :
      H a p = p := by
    by_cases h : p ∈ c.source
    · rw [on a p h, ha _ (fun he => hp ⟨c p, he, c.left_inv h⟩), c.left_inv h]
    · simp [H,h]
  have cont (a : ℂ ≃ₜ ℂ) (ha : ∀ z ∉ K, a z = z) : Continuous (H a) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases h : p ∈ c.source
    · have ne := invariant_target a sub ha (c.map_source h)
      exact ((c.continuousAt_symm ne).comp (f := a ∘ c)
        (a.continuous.continuousAt.comp (f := ⇑c) (c.continuousAt h))).congr
        ((c.open_source.eventually_mem h).mono fun q hq => (on a q hq).symm)
    · have hp : p ∉ c.symm '' K := by
        rintro ⟨z,hz,rfl⟩
        exact h (c.map_target (sub hz))
      have cl := (cp.image_of_continuousOn (c.symm.continuousOn.mono sub)).isClosed
      exact continuousAt_id.congr
        ((cl.isOpen_compl.eventually_mem hp).mono fun q hq => (away a ha q hq).symm)
  have inv (a : ℂ ≃ₜ ℂ) (ha : ∀ z ∉ K, a z = z) :
      Function.LeftInverse (H a.symm) (H a) := by
    intro p
    by_cases h : p ∈ c.source
    · have ne := invariant_target a sub ha (c.map_source h)
      rw [on a p h, on _ _ (c.map_target ne), c.right_inv ne, a.symm_apply_apply, c.left_inv h]
    · simp [H, h]
  have off' (z : ℂ) (hz : z ∉ K) : f.symm z = z := by
    exact f.symm_apply_eq.mpr (off z hz).symm
  let g : X ≃ₜ X := {
    toFun := H f
    invFun := H f.symm
    left_inv := inv f off
    right_inv := inv f.symm off'
    continuous_toFun := cont f off
    continuous_invFun := cont f.symm off' }
  exact ⟨g, on f, away f off⟩

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

private theorem positive_transplant (x : X) (f : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (cp : IsCompact K) (sub : K ⊆ (chartAt ℂ x).target)
    (off : ∀ z ∉ K, f z = z) (hf : ∀ w, ChartPositive f w) :
    ∃ g : X ≃ₜ X, PositiveC1 g ∧
      (∀ p ∈ (chartAt ℂ x).source, g p = (chartAt ℂ x).symm (f (chartAt ℂ x p))) ∧
      ∀ p ∉ (chartAt ℂ x).symm '' K, g p = p := by
  let c := chartAt ℂ x
  obtain ⟨g,on,away⟩ := transplant c f cp sub off
  refine ⟨g, PositiveC1.of_charts ?_, on, away⟩
  intro p
  by_cases h : p ∈ c.source
  · refine ⟨x,x,h,?_,?_⟩
    · rw [on _ h]
      exact c.map_target (invariant_target f sub off (c.map_source h))
    · apply (hf (c p)).congr
      filter_upwards [c.open_target.mem_nhds (c.map_source h)] with w hw
      change c (g (c.symm w)) = f w
      rw [on _ (c.map_target hw), c.right_inv hw, c.right_inv (invariant_target f sub off hw)]
  · have hp : p ∉ c.symm '' K := by
      rintro ⟨z,hz,rfl⟩
      exact h (c.map_target (sub hz))
    let d := chartAt ℂ p
    have hpd : p ∈ d.source := mem_chart_source _ _
    have cl := (cp.image_of_continuousOn (c.symm.continuousOn.mono sub)).isClosed
    have ev : ∀ᶠ w in 𝓝 (d p), d.symm w ∉ c.symm '' K :=
      (d.continuousAt_symm (d.map_source hpd)).eventually
        (cl.isOpen_compl.mem_nhds (by rw [d.left_inv hpd]; exact hp))
    refine ⟨p,p,hpd,by rwa [away p hp],?_⟩
    apply (chartPositive_id (d p)).congr
    filter_upwards [ev,d.open_target.mem_nhds (d.map_source hpd)] with w hw hw'
    change d (g (d.symm w)) = w
    rw [away _ hw, d.right_inv hw']

/-- Any two sufficiently close points near `x` can be matched by a
positive C¹ diffeomorphism equal to the identity off `U`. -/
theorem smooth_point_motion_on {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, ∀ p ∈ V, ∀ q ∈ V, ∃ g : X ≃ₜ X, PositiveC1 g ∧
      (∀ z ∉ U, g z = z) ∧ g p = q := by
  let c := chartAt ℂ x
  have hs : x ∈ c.source := mem_chart_source _ _
  have ht := c.map_source hs
  have nh : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds ht)
      ((c.continuousAt_symm ht).preimage_mem_nhds (hU.mem_nhds (by rwa [c.left_inv hs])))
  obtain ⟨r,rp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nh
  let b : ContDiffBump (c x) := ⟨r/2, r, by positivity, by linarith⟩
  have tc : Tendsto (fun t : X × X => c t.2 - c t.1) (𝓝 (x,x)) (𝓝 0) := by
    have t : ContinuousAt (fun t : X × X => c t.2 - c t.1) (x,x) :=
      ((c.continuousAt hs).comp (f := Prod.snd) continuousAt_snd).sub
        ((c.continuousAt hs).comp (f := Prod.fst) continuousAt_fst)
    simpa using t.tendsto
  obtain ⟨V,hV,W,hW,close⟩ := mem_nhds_prod_iff.mp (tc.eventually (bump_translation b))
  have sm := (c.continuousAt hs).preimage_mem_nhds (closedBall_mem_nhds _ b.rIn_pos)
  have sub : closedBall (c x) r ⊆ c.target := fun w hw => (hr hw).1
  refine ⟨_,inter_mem (inter_mem hV hW) (inter_mem (c.open_source.mem_nhds hs) sm),?_⟩
  intro p hp q hq
  obtain ⟨f,ef,hf⟩ := close (show (p,q) ∈ V ×ˢ W from ⟨hp.1.1,hq.1.2⟩)
  have off (w : ℂ) (hw : w ∉ closedBall (c x) r) : f w = w := by
    rw [ef,b.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hw)),zero_smul,add_zero]
  obtain ⟨g,hg,on,away⟩ := positive_transplant x f (isCompact_closedBall _ _) sub off hf
  refine ⟨g,hg,?_,?_⟩
  · intro z hz
    apply away
    rintro ⟨w,hw,rfl⟩
    exact hz (hr hw).2
  · rw [on _ hp.2.1, ef, b.one_of_mem_closedBall hp.2.2, one_smul]
    change c.symm (c p + (c q - c p)) = q
    rw [add_sub_cancel, c.left_inv hq.2.1]

/-- Move `x` to a nearby point without affecting the complement of `U`. -/
theorem smooth_point_motion {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∃ g : X ≃ₜ X, PositiveC1 g ∧ (∀ z ∉ U, g z = z) ∧ g x = y := by
  obtain ⟨V,hV,h⟩ := smooth_point_motion_on hU hx
  exact (eventually_mem_set.mpr hV).mono (h x (mem_of_mem_nhds hV))

end Teichmuller.Gardiner
