/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.LocalStokes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! # Energy across a compactly contained rectangle

Difference quotients give a direct length bound without assuming absolute
continuity on every line. On each line the integral of the quotient converges
to the endpoint displacement by the fundamental theorem for the primitive.
The truncated norms of these integrals are uniformly bounded. In the plane
the L² bound on differences allows passage to the limit in their L¹ norms. -/
open MeasureTheory Set Complex Filter Topology
noncomputable section
namespace Surface.Weyl

variable {a b c d l : ℝ} {e : ℂ} {D s : Set ℂ} {f g : ℂ → ℂ}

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

private theorem norm_difference_limit (cg : Continuous g) (dg : ∀ᵐ z, DifferentiableAt ℝ g z)
    (eg : Energy g) (he : ‖e‖ = 1) [IsFiniteMeasure (volume.restrict s)] :
    Tendsto (fun n => ∫ z in s, ‖diff g e n z‖)
      atTop (𝓝 (∫ z in s, ‖fderiv ℝ g z e‖)) := by
  obtain ⟨C,bd⟩ := eg e he
  let u (n : ℕ) (z : ℂ) := (‖diff g e n z‖ : ℂ)
  let v (z : ℂ) := (‖fderiv ℝ g z e‖ : ℂ)
  have meas (n) : AEStronglyMeasurable (u n) (volume.restrict s) :=
    (continuous_ofReal.comp (diff_continuous cg e n).norm).aestronglyMeasurable
  have lim : ∀ᵐ z ∂volume.restrict s, Tendsto (fun n => u n z) atTop (𝓝 (v z)) := by
    filter_upwards [ae_restrict_of_ae dg] with z dz
    exact continuous_ofReal.continuousAt.tendsto.comp (diff_limit dz e).norm
  have bnd : ∀ᶠ n in atTop, MemLp (u n) 2 (volume.restrict s) ∧
      (∫ z in s, ‖u n z‖^2) ≤ C := by
    filter_upwards [bd] with n hn
    refine ⟨(hn.1.restrict s).norm.ofReal,?_⟩
    simp only [u,norm_real,Real.norm_eq_abs,abs_norm]
    exact (setIntegral_le_integral ((square_iff hn.1.aestronglyMeasurable).mp hn.1)
      (Eventually.of_forall fun _ => sq_nonneg _)).trans hn.2
  have q := (weak_L2 meas lim bnd).2 (fun _ => 1) (memLp_const _)
  simp only [mul_one,u,v,integral_complex_ofReal] at q
  simpa only [Function.comp_def,ofReal_re] using continuous_re.continuousAt.tendsto.comp q

private theorem square_bound [IsFiniteMeasure (volume.restrict s)]
    (g : ℂ → ℂ) (mg : MemLp g 2 (volume.restrict s))
    (hab : a < b) (hl : 0 < l)
    (area : (∫ _ : ℂ in s, (1:ℝ)) = (b-a)*(d-c))
    (lo : l * (d-c) ≤ ∫ z in s, ‖g z‖) :
    l^2 * (d-c) ≤ (b-a) * ∫ z in s, ‖g z‖^2 := by
  have sq := (square_iff mg.aestronglyMeasurable).mp mg
  have norm := (mg.integrable (by norm_num)).norm
  have con : Integrable (fun _ : ℂ => (1:ℝ)) (volume.restrict s) := integrable_const _
  have est : (∫ z in s, (2*(b-a)*l) * ‖g z‖) ≤
      ∫ z in s, (b-a)^2 * ‖g z‖^2 + l^2 * 1 := by
    apply integral_mono (norm.const_mul _) ((sq.const_mul _).add (con.const_mul _))
    intro z
    change 2*(b-a)*l * ‖g z‖ ≤ (b-a)^2 * ‖g z‖^2 + l^2 * 1
    nlinarith [sq_nonneg ((b-a)*‖g z‖-l)]
  rw [integral_const_mul,integral_add (sq.const_mul _) (con.const_mul _),
    integral_const_mul,integral_const_mul,area] at est
  have pos := sub_pos.mpr hab
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*(b-a)*l by positivity)]

private theorem row_bound (cg : Continuous g) (eg : Energy g)
    (dg : ∀ᵐ z, DifferentiableAt ℝ g z) {E : ℝ × ℝ ≃ᵐ ℂ} (ce : Continuous E)
    (shift : ∀ x y t, E (x+t,y) = E (x,y) + t • e) (he : ‖e‖ = 1)
    (hab : a < b) (hcd : c < d) (hl : 0 < l)
    (vp : MeasurePreserving E ((volume.restrict (Ioo a b)).prod
      (volume.restrict (Ioo c d))) (volume.restrict s))
    [IsFiniteMeasure (volume.restrict s)]
    (lo : ∀ y ∈ Ioo c d, l ≤ ‖g (E (b,y)) - g (E (a,y))‖) :
    l * (d-c) ≤ ∫ z in s, ‖fderiv ℝ g z e‖ := by
  let F (n : ℕ) (p : ℝ × ℝ) := diff g e n (E p)
  let r (n : ℕ) (y : ℝ) := min l ‖∫ x in Ioo a b, F n (x,y)‖
  have cf (n : ℕ) : Continuous (F n) := (diff_continuous cg e n).comp ce
  have mr (n : ℕ) : AEStronglyMeasurable (r n) (volume.restrict (Ioo c d)) := by
    have m : StronglyMeasurable (fun y => ∫ x in Ioo a b, F n (x,y)) :=
      StronglyMeasurable.integral_prod_left (f := fun x y => F n (x,y)) (cf n).stronglyMeasurable
    exact (stronglyMeasurable_const.inf m.norm).aestronglyMeasurable
  have bd (n : ℕ) : ∀ᵐ y ∂volume.restrict (Ioo c d), ‖r n y‖ ≤ l := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ r n y from le_min hl.le (norm_nonneg _))]
    exact min_le_left _ _
  have tend : ∀ᵐ y ∂volume.restrict (Ioo c d), Tendsto (fun n => r n y) atTop (𝓝 l) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have line : Continuous (fun x : ℝ => g (E (x,y))) :=
      cg.comp (ce.comp (continuous_id.prodMk continuous_const))
    have t := line_limit _ line hab
    simp only [shift] at t
    have tn := (tendsto_const_nhds (x := l)).min t.norm
    rw [min_eq_left (lo y hy)] at tn
    exact tn
  have bound : Integrable (fun _ => l) (volume.restrict (Ioo c d)) := integrable_const _
  have lim := tendsto_integral_of_dominated_convergence _ mr bound bd (f := fun _ => l) tend
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_pos.mpr hcd).le,
    smul_eq_mul,mul_comm] at lim
  apply le_of_tendsto_of_tendsto lim (norm_difference_limit cg dg eg he)
  obtain ⟨C,seq⟩ := eg e he
  filter_upwards [seq] with n hn
  have ig := ((hn.1.restrict s).integrable (by norm_num)).norm
  have iF : Integrable (fun p => ‖F n p‖) ((volume.restrict (Ioo a b)).prod
      (volume.restrict (Ioo c d))) :=
    (vp.integrable_comp_emb E.measurableEmbedding).mpr ig
  rw [← vp.integral_comp' (fun z => ‖diff g e n z‖),integral_prod_symm _ iF]
  apply integral_mono (bound.mono' (mr n) (bd n)) iF.integral_prod_right
  exact fun y => (min_le_right _ _).trans (norm_integral_le_integral_norm _)

private theorem rectangle_energy (op : IsOpen D) (hf : Admissible D f)
    {E : ℝ × ℝ ≃ᵐ ℂ} (ce : Continuous E)
    (shift : ∀ x y t, E (x+t,y) = E (x,y) + t • e) (he : ‖e‖ = 1)
    (hab : a < b) (hcd : c < d) (hl : 0 < l)
    (ms : MeasurableSet s) (vp : MeasurePreserving E (volume.prod volume) volume)
    (pre : E ⁻¹' s = (Ioo a b) ×ˢ (Ioo c d))
    (inc : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, E (x,y) ∈ D)
    (lo : ∀ y ∈ Ioo c d, l ≤ ‖f (E (b,y)) - f (E (a,y))‖) :
    l^2 * (d-c) ≤ (b-a) * ∫ z in s, ‖fderiv ℝ f z e‖^2 := by
  let K := E '' (Icc a b ×ˢ Icc c d)
  have cp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image ce
  have incK : K ⊆ D := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact inc x hx y hy
  have sub : s ⊆ K := by
    intro z hz
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
    have h : (x,y) ∈ E ⁻¹' s := hz
    rw [pre] at h
    exact ⟨(x,y),⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩,rfl⟩
  let : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ];exact (measure_mono sub).trans_lt cp.measure_lt_top⟩
  obtain ⟨g,cg,_,dg,eg,eq⟩ := hf.cutoff op cp incK
  have mp := vp.restrict_preimage ms
  rw [pre,← Measure.prod_restrict] at mp
  have area : (∫ _ : ℂ in s, (1:ℝ)) = (b-a)*(d-c) := by
    rw [← mp.integral_comp' (fun _ => (1:ℝ)), integral_prod _ (integrable_const _),
      setIntegral_const,setIntegral_const,Real.volume_real_Ioo,Real.volume_real_Ioo,
      max_eq_left (sub_pos.mpr hab).le,max_eq_left (sub_pos.mpr hcd).le]
    simp
  have low (y) (hy : y ∈ Ioo c d) : l ≤ ‖g (E (b,y)) - g (E (a,y))‖ := by
    have atEnd (x) (hx : x ∈ Icc a b) : g (E (x,y)) = f (E (x,y)) :=
      (eq _ ⟨(x,y),⟨hx,Ioo_subset_Icc_self hy⟩,rfl⟩).self_of_nhds
    rw [atEnd b (right_mem_Icc.mpr hab.le),atEnd a (left_mem_Icc.mpr hab.le)]
    exact lo y hy
  have bound := row_bound cg eg dg ce shift he hab hcd hl mp low
  have tot := square_bound _ ((eg.memLp cg dg he).restrict s) hab hl area bound
  refine tot.trans_eq (congrArg (fun r : ℝ => (b-a)*r) ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ms] with z hz
  rw [(eq z (sub hz)).fderiv_eq (𝕜 := ℝ)]

variable {x₀ x₁ y₀ y₁ : ℝ}

private theorem coords (x y : ℝ) : measurableEquivRealProd.symm (x,y) = x + y * I := by
  apply Complex.ext <;> simp

/-- The horizontal Dirichlet energy controls displacement between vertical sides. -/
theorem horizontal_energy (op : IsOpen D) (hf : Admissible D f)
    (hx : x₀ < x₁) (hy : y₀ < y₁) (hl : 0 < l)
    (inc : ∀ z : ℂ, z.re ∈ Icc x₀ x₁ → z.im ∈ Icc y₀ y₁ → z ∈ D)
    (lo : ∀ y ∈ Ioo y₀ y₁, l ≤ ‖f (x₁ + y * I) - f (x₀ + y * I)‖) :
    l^2 * (y₁-y₀) ≤ (x₁-x₀) * ∫ z in {z : ℂ | z.re ∈ Ioo x₀ x₁ ∧ z.im ∈ Ioo y₀ y₁},
      ‖fderiv ℝ f z 1‖^2 := by
  apply rectangle_energy op hf (E := measurableEquivRealProd.symm) _ _ norm_one hx hy hl _
    (volume_preserving_equiv_real_prod.symm measurableEquivRealProd) _ _ _
  · exact Complex.equivRealProdCLM.symm.continuous
  · intro x y t
    rw [coords,coords,real_smul,ofReal_add]
    ring
  · exact (measurableSet_Ioo.preimage continuous_re.measurable).inter
      (measurableSet_Ioo.preimage continuous_im.measurable)
  · rfl
  · intro x u y v
    exact inc _ u v
  · intro y h
    rw [coords,coords]
    exact lo _ h

/-- The vertical Dirichlet energy controls displacement between horizontal sides. -/
theorem vertical_energy (op : IsOpen D) (hf : Admissible D f)
    (hx : x₀ < x₁) (hy : y₀ < y₁) (hl : 0 < l)
    (inc : ∀ z : ℂ, z.re ∈ Icc x₀ x₁ → z.im ∈ Icc y₀ y₁ → z ∈ D)
    (lo : ∀ x ∈ Ioo x₀ x₁, l ≤ ‖f (x + y₁ * I) - f (x + y₀ * I)‖) :
    l^2 * (x₁-x₀) ≤ (y₁-y₀) * ∫ z in {z : ℂ | z.re ∈ Ioo x₀ x₁ ∧ z.im ∈ Ioo y₀ y₁},
      ‖fderiv ℝ f z I‖^2 := by
  let E := (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).trans measurableEquivRealProd.symm
  have mp : MeasurePreserving E (volume.prod volume) volume :=
    (volume_preserving_equiv_real_prod.symm measurableEquivRealProd).comp
      Measure.measurePreserving_swap
  have eq (x y) : E (x,y) = y + x * I := coords y x
  apply rectangle_energy op hf (E := E) _ _ norm_I hy hx hl _ mp _ _ _
  · exact Complex.equivRealProdCLM.symm.continuous.comp continuous_swap
  · intro x y t
    rw [eq,eq,real_smul,ofReal_add]
    ring
  · exact (measurableSet_Ioo.preimage continuous_re.measurable).inter
      (measurableSet_Ioo.preimage continuous_im.measurable)
  · ext ⟨x,y⟩
    exact and_comm
  · intro y v x u
    exact inc _ u v
  · intro x h
    rw [eq,eq]
    exact lo _ h

end Surface.Weyl
end
