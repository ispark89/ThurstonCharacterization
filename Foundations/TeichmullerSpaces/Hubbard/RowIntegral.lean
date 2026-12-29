/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces
public import Foundations.Quasiconformal.Weyl.StripEnergy

@[expose] public section
open Surface Surface.Weyl Set Filter Topology MeasureTheory Complex
noncomputable section
namespace Teichmuller.Hubbard

variable {a b c d : ℝ} {D s : Set ℂ} {f g : ℂ → ℂ}

private theorem line_limit (h : ℝ → ℂ) (ch : Continuous h) (hab : a < b) :
    Tendsto (fun n => ∫ x in Ioo a b, (step n : ℂ)⁻¹ * (h (x + step n) - h x))
      atTop (𝓝 (h b - h a)) := by
  let H (x : ℝ) := ∫ t in (0:ℝ)..x, h t
  have lim (x : ℝ) : Tendsto (fun n => (step n : ℂ)⁻¹ * (H (x + step n) - H x))
      atTop (𝓝 (h x)) := by
    have der : HasDerivAt H (h x) x :=
      intervalIntegral.integral_hasDerivAt_right (ch.intervalIntegrable _ _)
        ch.stronglyMeasurable.stronglyMeasurableAtFilter ch.continuousAt
    simpa only [Function.comp_def,real_smul,ofReal_inv] using
      der.tendsto_slope_zero_right.comp step_limit
  have sub (u v : ℝ) : (∫ x in u..v, h x) = H v - H u :=
    (intervalIntegral.integral_interval_sub_left
      (ch.intervalIntegrable _ _) (ch.intervalIntegrable _ _)).symm
  apply (lim b |>.sub (lim a)).congr'
  filter_upwards with n
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun x => h (x + step n))
      ((ch.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      (ch.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,sub,sub]
  ring

private theorem diff_l1 (cg : Continuous g) (dg : ∀ᵐ z, DifferentiableAt ℝ g z)
    (eg : Energy g) [IsFiniteMeasure (volume.restrict s)] :
    Tendsto (fun n => ∫ z in s, ‖diff g 1 n z - fderiv ℝ g z 1‖) atTop (𝓝 0) := by
  let v (z : ℂ) := fderiv ℝ g z 1
  let u (n : ℕ) (z : ℂ) := (‖diff g 1 n z - v z‖ : ℂ)
  have mv : MemLp v 2 (volume.restrict s) := (eg.memLp cg dg norm_one).restrict s
  have iv := (square_iff mv.aestronglyMeasurable).mp mv
  obtain ⟨C,bd⟩ := eg 1 norm_one
  have meas (n) : AEStronglyMeasurable (u n) (volume.restrict s) :=
    continuous_ofReal.comp_aestronglyMeasurable
      (((diff_continuous cg 1 n).aestronglyMeasurable.sub mv.aestronglyMeasurable).norm)
  have lim : ∀ᵐ z ∂volume.restrict s, Tendsto (fun n => u n z) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae dg] with z dz
    simpa [u,v,Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp
      ((diff_limit dz 1).sub_const (fderiv ℝ g z 1)).norm
  have bnd : ∀ᶠ n in atTop, MemLp (u n) 2 (volume.restrict s) ∧
      (∫ z in s, ‖u n z‖^2) ≤ 2*C+2*(∫ z in s, ‖v z‖^2) := by
    filter_upwards [bd] with n hn
    have mn := hn.1.restrict s
    have un : MemLp (u n) 2 (volume.restrict s) := (mn.sub mv).norm.ofReal
    have i := (square_iff mn.aestronglyMeasurable).mp mn
    have e := setIntegral_le_integral (s := s)
      ((square_iff hn.1.aestronglyMeasurable).mp hn.1)
      (Eventually.of_forall fun _ => sq_nonneg _)
    refine ⟨un,?_⟩
    apply le_trans (integral_mono ((square_iff (meas n)).mp un)
      ((i.const_mul (2:ℝ)).add (iv.const_mul (2:ℝ))) ?_)
    · simp only [Pi.add_apply]
      rw [integral_add (i.const_mul _) (iv.const_mul _),integral_const_mul,integral_const_mul]
      linarith [hn.2]
    intro z
    simp only [Pi.add_apply,u,norm_real,Real.norm_eq_abs,abs_norm]
    nlinarith [sq_nonneg (‖diff g 1 n z‖ - ‖v z‖),
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (diff g 1 n z) (v z)) 2]
  have q := (weak_L2 (v := fun _ => 0) meas lim bnd).2 (fun _ => 1) (memLp_const _)
  simp only [mul_one,u,integral_complex_ofReal,integral_zero] at q
  simpa only [Function.comp_def,ofReal_re,zero_re,v] using continuous_re.continuousAt.tendsto.comp q

private theorem row_product_limit {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : ℕ → ℝ × ℝ → ℂ} {V : ℝ × ℝ → ℂ} {r : ℝ → ℂ}
    (cf : ∀ n, Continuous (F n)) (cr : Continuous r) (iv : Integrable V (μ.prod ν))
    (iF : ∀ᶠ n in atTop, Integrable (F n) (μ.prod ν))
    (lim : Tendsto (fun n => ∫ p, ‖F n p - V p‖ ∂μ.prod ν) atTop (𝓝 0))
    (rows : ∀ y, Tendsto (fun n => ∫ x, F n (x,y) ∂μ) atTop (𝓝 (r y))) :
    ∀ᵐ y ∂ν, (∫ x, V (x,y) ∂μ) = r y := by
  let R (n : ℕ) (y : ℝ) := min 1 ‖(∫ x, F n (x,y) ∂μ) - ∫ x, V (x,y) ∂μ‖
  let h (y : ℝ) := min 1 ‖r y - ∫ x, V (x,y) ∂μ‖
  have mr (n) : AEStronglyMeasurable (R n) ν :=
    aestronglyMeasurable_const.inf
      (((cf n).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable.sub
        iv.integral_prod_right.aestronglyMeasurable).norm)
  have mh : AEStronglyMeasurable h ν :=
    aestronglyMeasurable_const.inf
      ((cr.aestronglyMeasurable.sub iv.integral_prod_right.aestronglyMeasurable).norm)
  have hn : 0 ≤ h := fun _ => le_min zero_le_one (norm_nonneg _)
  have bd (n) : ∀ᵐ y ∂ν, ‖R n y‖ ≤ 1 := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ R n y from le_min zero_le_one (norm_nonneg _))]
    exact min_le_left _ _
  have ih : Integrable h ν := (integrable_const (1:ℝ)).mono' mh (Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (hn y)]; exact min_le_left _ _)
  have td : ∀ᵐ y ∂ν, Tendsto (fun n => R n y) atTop (𝓝 (h y)) :=
    Eventually.of_forall fun y => tendsto_const_nhds.min ((rows y).sub_const _).norm
  have dom := tendsto_integral_of_dominated_convergence _ mr (integrable_const _) bd td
  have le : (∫ y, h y ∂ν) ≤ 0 := by
    apply le_of_tendsto_of_tendsto dom lim
    filter_upwards [iF] with n fn
    have i : Integrable (fun p => ‖F n p - V p‖) (μ.prod ν) := (fn.sub iv).norm
    rw [integral_prod_symm _ i]
    apply integral_mono_ae ((integrable_const _).mono' (mr n) (bd n)) i.integral_prod_right
    filter_upwards [fn.prod_left_ae,iv.prod_left_ae] with y fy vy
    unfold R
    rw [← integral_sub fy vy]
    exact (min_le_right _ _).trans (norm_integral_le_integral_norm _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn ih).mp
    (le_antisymm le (integral_nonneg hn))] with y e
  by_contra bad
  exact (lt_min zero_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm bad)))).ne' e

private theorem row_global (cg : Continuous g) (dg : ∀ᵐ z, DifferentiableAt ℝ g z)
    (eg : Energy g) (ab : a < b) :
    ∀ᵐ y ∂volume.restrict (Ioo c d), (∫ x in Ioo a b, fderiv ℝ g (xy x y) 1) =
      g (xy b y) - g (xy a y) := by
  let E := measurableEquivRealProd.symm
  let s := {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d}
  have ce : Continuous E := Complex.equivRealProdCLM.symm.continuous
  have ms : MeasurableSet s := (measurableSet_Ioo.preimage continuous_re.measurable).inter
      (measurableSet_Ioo.preimage continuous_im.measurable)
  have mp := (volume_preserving_equiv_real_prod.symm measurableEquivRealProd).restrict_preimage ms
  rw [show E ⁻¹' s = (Ioo a b) ×ˢ (Ioo c d) from rfl,Measure.volume_eq_prod,← Measure.prod_restrict] at mp
  have sub : s ⊆ E '' (Icc a b ×ˢ Icc c d) :=
    fun z hz => ⟨(z.re,z.im),⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩,
      measurableEquivRealProd.symm_apply_apply z⟩
  let : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono sub).trans_lt ((isCompact_Icc.prod isCompact_Icc).image ce).measure_lt_top⟩
  let F (n : ℕ) (p : ℝ × ℝ) := diff g 1 n (E p)
  let V (p : ℝ × ℝ) := fderiv ℝ g (E p) 1
  have eq (x y : ℝ) : E (x,y) = xy x y := xy_coords (x,y)
  simp_rw [← eq]
  apply row_product_limit (F := F) (V := V)
  · exact fun n => (diff_continuous cg _ n).comp ce
  · exact (cg.comp (ce.comp (continuous_const.prodMk continuous_id))).sub
      (cg.comp (ce.comp (continuous_const.prodMk continuous_id)))
  · exact (mp.integrable_comp_emb E.measurableEmbedding).mpr
      (((eg.memLp cg dg norm_one).restrict s).integrable (by norm_num))
  · obtain ⟨_,bd⟩ := eg 1 norm_one
    filter_upwards [bd] with n hn
    exact (mp.integrable_comp_emb E.measurableEmbedding).mpr
      ((hn.1.restrict s).integrable (by norm_num))
  · apply (diff_l1 (s := s) cg dg eg).congr'
    filter_upwards with n
    exact (mp.integral_comp' (fun z => ‖diff g 1 n z - fderiv ℝ g z 1‖)).symm
  intro y
  have ch : Continuous (fun x : ℝ => g (E (x,y))) :=
    cg.comp (ce.comp (continuous_id.prodMk continuous_const))
  have shift (x t : ℝ) : E (x+t,y) = E (x,y) + t • (1:ℂ) := by
    rw [eq,eq]; simp [xy,real_smul]; ring
  simpa only [F,diff,shift] using line_limit _ ch ab

/-- The horizontal fundamental theorem on almost every row of a compact
subrectangle of an admissible map. -/
theorem row_integral (op : IsOpen D) (ad : Admissible D f) (ab : a < b) (_cd : c < d)
    (sub : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, xy x y ∈ D) :
    ∀ᵐ y ∂volume.restrict (Ioo c d), (∫ x in Ioo a b, fderiv ℝ f (xy x y) 1) =
      f (xy b y) - f (xy a y) := by
  let E := fun p : ℝ × ℝ => xy p.1 p.2
  have ce : Continuous E := by unfold E xy; fun_prop
  have cp := (isCompact_Icc (a := a) (b := b) |>.prod (isCompact_Icc (a := c) (b := d))).image ce
  obtain ⟨g,cg,_,dg,eg,eq⟩ := ad.cutoff op cp (by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩; exact sub x hx y hy)
  filter_upwards [row_global (c := c) (d := d) cg dg eg ab,ae_restrict_mem measurableSet_Ioo] with y row hy
  have ev (x) (hx : x ∈ Icc a b) : g =ᶠ[𝓝 (xy x y)] f :=
    eq _ ⟨(x,y),⟨hx,Ioo_subset_Icc_self hy⟩,rfl⟩
  rw [← (ev b ⟨ab.le,le_rfl⟩).eq_of_nhds,← (ev a ⟨le_rfl,ab.le⟩).eq_of_nhds,← row]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [(ev x (Ioo_subset_Icc_self hx)).fderiv_eq (𝕜 := ℝ)]
end Teichmuller.Hubbard
