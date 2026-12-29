/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.AreaClass
public import Foundations.TeichmullerSpaces.Hubbard.Comparison
public import Foundations.Quasiconformal.Rings.InverseRing

@[expose] public section
/-! # Area transport by an oriented quasiconformal homeomorphism -/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Function
open Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
section
variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {g : X ≃ₜ Z} {L : ℝ}

/-- In overlapping preferred charts the Jacobian pushes planar area
forward exactly. The one-sided ring hypothesis suffices. -/
theorem chart_jacobian_image (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (x : X) (y : Z) {D : Set ℂ} (op : IsOpen D)
    (ha : D ⊆ (chartAt ℂ x).target) (hb : ∀ z ∈ D, g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source) :
    let w := chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm
    ContinuousOn w D ∧ (∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ w z)) ∧
      Measure.map w ((volume.restrict D).withDensity
        (fun z => ENNReal.ofReal (jac (fderiv ℝ w z)))) = volume.restrict (w '' D) := by
  let w := chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm
  obtain ⟨k,_,lt,bd⟩ := preferred_bounds b pos g orient qc
  obtain ⟨r,c,i⟩ := qc.patch ((localParam x).hol.mono ha)
    ((chartAt ℂ x).symm.injOn.mono ha) y hb
  have nn : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ w z) := by
    filter_upwards [bd x y] with z h hz
    rw [jac_eq]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
      ((h (ha hz) (hb z hz)).2.trans (mul_le_of_le_one_left (norm_nonneg _) lt.le)) 2)
  refine ⟨c,nn,jacobian_image op (r.admissible op c i) i
    (fun o h => r.open_image op o h) nn ?_⟩
  filter_upwards [bd x y] with z h hz using jac_zero lt (h (ha hz) (hb z hz)).2

/-- The area measure has density ρ in each preferred coordinate. A chart
is only used on an open subset on which it is a homeomorphism. -/
def ChartDensity {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [MeasurableSpace Y] (m : Measure Y) (ρ : Y → ℂ → ℝ) : Prop :=
  ∀ (x : Y) (U : Set Y), IsOpen U → U ⊆ (chartAt ℂ x).source →
    m.restrict U = Measure.map (chartAt ℂ x).symm
      ((volume.restrict (chartAt ℂ x '' U)).withDensity (fun z => ENNReal.ofReal (ρ x z)))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]
  {m : Measure X} {n : Measure Z} {ρ : X → ℂ → ℝ} {σ : Z → ℂ → ℝ}
  {J : X → ℝ}
omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem ChartDensity.apply (hm : ChartDensity m ρ) (x : X) (U : Set X)
    (op : IsOpen U) (sub : U ⊆ (chartAt ℂ x).source) :
    m U = ∫⁻ z in (chartAt ℂ x '' U), ENNReal.ofReal (ρ x z) := by
  let a := chartAt ℂ x
  have c : ContinuousOn a.symm (a '' U) :=
    a.symm.continuousOn.mono (image_subset_iff.mpr fun _ h => a.map_source (sub h))
  have o := a.isOpen_image_of_subset_source op sub
  have me := (c.aemeasurable (μ := volume) o.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (ρ x z)))
  calc
    m U = m.restrict U univ := by simp
    _ = _ := by
      rw [hm x U op sub,Measure.map_apply_of_aemeasurable me MeasurableSet.univ,
        preimage_univ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]

/-- The change of variables formula on every open chart overlap.
Both densities are area densities in planar units. -/
theorem area_transfer_on (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (hm : ChartDensity m ρ) (hn : ChartDensity n σ)
    (hρ : ∀ x, Measurable (ρ x)) (pρ : ∀ x z, 0 ≤ ρ x z)
    (hσ : ∀ y, Measurable (σ y)) (hJ : Measurable J)
    (x : X) (y : Z) (U : Set X) (op : IsOpen U) (ha : U ⊆ (chartAt ℂ x).source)
    (hb : g '' U ⊆ (chartAt ℂ y).source)
    (ratio : ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      let w := chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm
      J ((chartAt ℂ x).symm z) * ρ x z = σ y (w z) * jac (fderiv ℝ w z)) :
    (∫⁻ v in U, ENNReal.ofReal (J v) ∂m) = n (g '' U) := by
  let a := chartAt ℂ x
  let d := chartAt ℂ y
  let w := d ∘ g ∘ a.symm
  let D := a '' U
  have od : IsOpen D := a.isOpen_image_of_subset_source op ha
  have da : D ⊆ a.target := image_subset_iff.mpr fun _ h => a.map_source (ha h)
  have db (z) (h : z ∈ D) : g (a.symm z) ∈ d.source := by
    obtain ⟨t,ht,rfl⟩ := h
    rw [a.left_inv (ha ht)]
    exact hb (mem_image_of_mem _ ht)
  have im : d '' (g '' U) = w '' D := by
    rw [image_image,image_image]
    refine image_congr fun t ht => ?_
    simp only [w,comp_apply,a.left_inv (ha ht)]
  obtain ⟨c,nn,push⟩ := chart_jacobian_image b pos orient qc x y od da db
  have ca := (a.symm.continuousOn.mono da).aemeasurable (μ := volume) od.measurableSet
  have cw := c.aemeasurable (μ := volume) od.measurableSet
  have mj : Measurable (fun z => ENNReal.ofReal (jac (fderiv ℝ w z))) := by
    apply Measurable.ennreal_ofReal
    exact (show Continuous (fun T : ℂ →L[ℝ] ℂ => jac T) by unfold jac; fun_prop).measurable.comp
      (measurable_fderiv ℝ w)
  have ma := (hρ x).ennreal_ofReal
  have md := (hσ y).ennreal_ofReal
  erw [hn.apply y _ (g.isOpenMap U op) hb,im,← push,
    lintegral_map' md.aemeasurable (cw.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ mj.aemeasurable (md.comp_aemeasurable cw),
    hm x U op ha,lintegral_map' hJ.ennreal_ofReal.aemeasurable
      (ca.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ ma.aemeasurable (hJ.ennreal_ofReal.comp_aemeasurable ca)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem od.measurableSet,ae_restrict_of_ae nn,ae_restrict_of_ae ratio]
    with z hz p e
  simp only [Pi.mul_apply,comp_apply]
  rw [← ENNReal.ofReal_mul (pρ x z),← ENNReal.ofReal_mul (p hz)]
  exact congrArg ENNReal.ofReal ((mul_comm _ _).trans
    ((e (da hz) (db z hz)).trans (mul_comm _ _)))

/-- Glue the area formulas as an equality of measures. Only the target
measure is assumed finite. The source Jacobian is integrable as a consequence
when it is nonnegative almost everywhere. -/
theorem area_transfer_measure [CompactSpace X] [IsFiniteMeasure n]
    (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (hm : ChartDensity m ρ) (hn : ChartDensity n σ)
    (hρ : ∀ x, Measurable (ρ x)) (pρ : ∀ x z, 0 ≤ ρ x z)
    (hσ : ∀ y, Measurable (σ y)) (hJ : Measurable J)
    (ratio : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      let w := chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm
      J ((chartAt ℂ x).symm z) * ρ x z = σ y (w z) * jac (fderiv ℝ w z)) :
    m.withDensity (fun x => ENNReal.ofReal (J x)) = Measure.map g.symm n := by
  let V (x : X) := (chartAt ℂ x).source ∩ g ⁻¹' (chartAt ℂ (g x)).source
  have o (x) : IsOpen (V x) :=
    (chartAt ℂ x).open_source.inter ((chartAt ℂ (g x)).open_source.preimage g.continuous)
  obtain ⟨F,cov⟩ := isCompact_univ.elim_finite_subcover V o (fun x _ =>
    mem_iUnion.mpr ⟨x,mem_chart_source _ _,mem_chart_source _ _⟩)
  have cover : ⋃₀ (V '' (F : Set X)) = univ := by
    rw [sUnion_image]
    exact eq_univ_of_univ_subset cov
  have eq (x : X) (U : Set X) (op : IsOpen U) (sub : U ⊆ V x) :
      Measure.map g.symm n U = m.withDensity (fun x => ENNReal.ofReal (J x)) U := by
    rw [Measure.map_apply g.symm.continuous.measurable op.measurableSet,
      g.preimage_symm,withDensity_apply _ op.measurableSet]
    exact (area_transfer_on b pos orient qc hm hn hρ pρ hσ hJ x (g x) U op
      (fun _ h => (sub h).1) (image_subset_iff.mpr fun _ h => (sub h).2) (ratio x (g x))).symm
  symm
  refine Measure.ext_of_generateFrom_of_cover BorelSpace.measurable_eq
    (F.countable_toSet.image V) isPiSystem_isOpen cover (fun _ _ => measure_ne_top _ _) ?_ ?_
  · rintro _ ⟨x,_,rfl⟩ W ow
    exact eq x _ (IsOpen.inter ow (o x)) inter_subset_right
  · rintro _ ⟨x,_,rfl⟩
    exact eq x _ (o x) Subset.rfl

/-- A quadratic differential supplies the source density and a length
density r supplies the target density r². The integral is the target
mass, with no extra normalization factor. -/
theorem area_transfer [CompactSpace X] [IsFiniteMeasure n]
    (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    {P : Set X} (q : QuadraticDifferential P) (r : Z → ℂ → ℝ)
    (hm : ChartDensity m (fun x z => ‖coeff q x z‖))
    (hn : ChartDensity n (fun y z => r y z ^ 2))
    (hq : ∀ x, Measurable (fun z => ‖coeff q x z‖))
    (hr : ∀ y, Measurable (r y)) (hJ : Measurable J) (nn : 0 ≤ᵐ[m] J)
    (ratio : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      let w := chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm
      J ((chartAt ℂ x).symm z) * ‖coeff q x z‖ = r y (w z) ^ 2 * jac (fderiv ℝ w z)) :
    (∫ v, J v ∂m) = n.real univ := by
  have push := area_transfer_measure b pos orient qc hm hn hq (fun _ _ => norm_nonneg _)
    (fun y => (hr y).pow_const 2) hJ ratio
  rw [integral_eq_lintegral_of_nonneg_ae nn hJ.aestronglyMeasurable,
    ← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,push,
    Measure.map_apply g.symm.continuous.measurable MeasurableSet.univ,preimage_univ]
  rfl

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- The real-valued chart formula determines the natural area measure
itself, including its restriction to arbitrary open chart patches. -/
theorem NaturalArea.chartDensity [IsFiniteMeasure m] {P : Set X} {q : QuadraticDifferential P}
    (hm : NaturalArea q m) : ChartDensity m (fun x z => ‖coeff q x z‖) := by
  classical
  intro x U op sub
  let a := chartAt ℂ x
  let D := a '' U
  have mt : MeasurableSet D := (a.isOpen_image_of_subset_source op sub).measurableSet
  have da : D ⊆ a.target := image_subset_iff.mpr fun _ h => a.map_source (sub h)
  let b := D.piecewise a.symm (fun _ => x)
  have mb : Measurable b :=
    (a.symm.continuousOn.mono da).measurable_piecewise continuousOn_const mt
  have same (z) (hz : z ∈ D) : b z = a.symm z := by simp [b,hz]
  have ae : (a.symm : ℂ → X) =ᵐ[(volume.restrict D).withDensity
      (fun z => ENNReal.ofReal ‖coeff q x z‖)] b :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem mt).mono (fun z hz => (same z hz).symm))
  rw [Measure.map_congr ae]
  ext1 W mw
  let A := b ⁻¹' W ∩ D
  have ma : MeasurableSet A := (mw.preimage mb).inter mt
  have suba : A ⊆ a.target := inter_subset_right.trans da
  have im : a.symm '' A = W ∩ U := by
    ext t
    constructor
    · rintro ⟨z,⟨hz,hD⟩,rfl⟩
      refine ⟨by rw [← same z hD]; exact hz,?_⟩
      obtain ⟨u,hu,rfl⟩ := hD
      rwa [a.left_inv (sub hu)]
    · rintro ⟨ht,hu⟩
      have mem : a t ∈ D := mem_image_of_mem _ hu
      exact ⟨a t,⟨show b (a t) ∈ W by rw [same _ mem,a.left_inv (sub hu)];exact ht,
        mem⟩,a.left_inv (sub hu)⟩
  have integ : IntegrableOn (fun z => ‖coeff q x z‖) A :=
    (q.integrable ⟨a,chart_mem_atlas _ _⟩).mono_set suba
  rw [Measure.restrict_apply mw,Measure.map_apply mb mw,withDensity_apply _ (mw.preimage mb),
    Measure.restrict_restrict (mw.preimage mb),← im,
    ← ofReal_integral_eq_lintegral_ofReal integ (Eventually.of_forall (fun _ => norm_nonneg _)),
    ← hm x A ma suba,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) ω X] in
theorem measurable_coeff_norm {P : Set X} (fin : P.Finite) (q : QuadraticDifferential P) (x : X) :
    Measurable (fun z => ‖coeff q x z‖) := by
  classical
  let a := chartAt ℂ x
  let e : Coordinate X := ⟨a,chart_mem_atlas _ _⟩
  let D := a.target ∩ a.symm ⁻¹' Pᶜ
  have op : IsOpen D := a.symm.continuousOn.isOpen_inter_preimage a.open_target
    fin.isClosed.isOpen_compl
  have co : ContinuousOn (coeff q x) D :=
    fun z hz => (q.analytic e z hz.1 hz.2).continuousAt.continuousWithinAt
  have eq : D.piecewise (coeff q x) (fun _ => 0) = coeff q x := by
    funext z
    by_cases h : z ∈ D
    · exact piecewise_eq_of_mem _ _ _ h
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact (q.zero_off e z (by by_cases hz : z ∈ a.target; exact Or.inr (by by_contra n; exact h ⟨hz,n⟩); exact Or.inl hz)).symm
  exact (eq ▸ co.measurable_piecewise continuousOn_const op.measurableSet :
    Measurable (coeff q x)).norm

theorem jac_comp_scale (T : ℂ →L[ℝ] ℂ) (d : ℂ) :
    jac (T.comp (scale d)) = jac T * ‖d‖ ^ 2 := by
  have det : (T.comp (scale d)).det = T.det * (scale d).det :=
    LinearMap.det_comp T.toLinearMap (scale d).toLinearMap
  rw [← det_eq_jac,det,det_eq_jac,det_eq_jac,Complex.sq_norm]
  congr 1
  change (star ((1:ℂ) * d) * (Complex.I * d)).im = _
  simp [Complex.normSq_apply]

/-- Assemble the comparison inputs from a normalized differential, a
target length density, and the differential in those two frames.
The target mass is independent of the competitor. -/
theorem NaturalArea.flatIntegrals_of_transfer [CompactSpace X] [ConnectedSpace X]
    [IsFiniteMeasure m] [IsFiniteMeasure n]
    (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    {P : Set X} (fin : P.Finite) {q : QuadraticDifferential P}
    (hm : NaturalArea q m) (area : q.area univ = 1)
    {K : ℝ} (hp : 0 < K) (r : Z → ℂ → ℝ)
    (hn : ChartDensity n (fun y z => r y z ^ 2)) (mass : n.real univ = 1/K)
    (hr : ∀ y, Measurable (r y)) (hJ : Measurable J) {H : X → ℝ}
    (frame : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      let w := chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm
      let v := (chartAt ℂ x).symm z
      ∃ (d : ℂ) (T : ℂ →L[ℝ] ℂ), d ≠ 0 ∧ d^2 = -coeff q x z ∧ 0 < r y (w z) ∧
        fderiv ℝ w z = T.comp (scale d) ∧ r y (w z) * ‖T 1‖ = H v ∧
        r y (w z) ^ 2 * jac T = J v) : FlatIntegrals q g K m H J := by
  have read : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source → Reads q g H J x y z := by
    intro x y
    filter_upwards [frame x y] with z f az bz
    obtain ⟨d,T,nd,ds,rp,der,sp,ja⟩ := f az bz
    refine ⟨d,T,_,nd,ds,inv_pos.mpr rp,der,?_,?_⟩
    · rw [← sp,inv_mul_cancel_left₀ rp.ne']
    · rw [← ja,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ rp.ne')]
  have nn : 0 ≤ᵐ[m] J := by
    apply (hm.charts area g (fun t => 0 ≤ J t)).mpr
    intro x y
    filter_upwards [read x y,preferred_sharp b pos g orient qc x y] with z f bd az bz
    have le := (read_bound qc.1 hp (f az bz) (bd az bz)).2.1
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans le) (zero_lt_one.trans_le qc.1)
  apply hm.flatIntegrals area read
  refine (area_transfer b pos orient qc q r hm.chartDensity hn
    (measurable_coeff_norm fin q) hr hJ nn ?_).trans mass
  intro x y
  filter_upwards [frame x y] with z f az bz
  obtain ⟨d,T,nd,ds,rp,der,sp,ja⟩ := f az bz
  dsimp only
  rw [der,jac_comp_scale,← ja,← norm_pow,ds,norm_neg,mul_assoc]

end
end Teichmuller.Hubbard
end
