/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.QCEquivalence
public import Foundations.Quasiconformal.Tensor.LocalAdmissible
public import Foundations.TeichmullerSpaces.Gardiner.ThinCollarRelativeLimit

@[expose] public section
open Set Filter Topology MeasureTheory Metric Surface Surface.FiniteType
open Surface.Beltrami Surface.Weyl Quasiconformal.Tensor
open Complex
open scoped Manifold ContDiff ComplexConjugate Thurston.Sphere
noncomputable section
namespace Surface.Weyl

/-- A locally Lipschitz map has the difference-energy bound on each compact
subset of an open patch. -/
theorem localEnergy_of_lipschitzOn {D : Set ℂ} {f : ℂ → ℂ} {L : NNReal}
    (op : IsOpen D) (lip : LipschitzOnWith L f D) : LocalEnergy D f := by
  intro s cp sub a ha
  obtain ⟨δ,dp,inc⟩ := cp.exists_cthickening_subset_open op sub
  refine ⟨∫ _ : ℂ in s, (L:ℝ)^2,?_⟩
  filter_upwards [step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds dp)] with n hn
  have sh (z : ℂ) (hz : z ∈ s) : z + step n • a ∈ D := by
    apply inc
    apply mem_cthickening_of_dist_le _ z _ s hz
    rw [add_comm,dist_add_self_left,norm_smul,ha,mul_one,Real.norm_of_nonneg (step_pos n).le]
    exact hn.le
  have c := lip.continuousOn
  have cd : ContinuousOn (diff f a n) s :=
    ((c.comp (continuous_id.add continuous_const).continuousOn sh).sub (c.mono sub)).const_mul _
  apply integral_mono_ae ((cd.norm.pow 2).integrableOn_compact cp)
    (integrableOn_const (C := (L:ℝ)^2) cp.measure_lt_top.ne)
  filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
  have b := lip.dist_le_mul _ (sh z hz) _ (sub hz)
  rw [dist_eq_norm,add_comm z,dist_add_self_left,norm_smul,ha,mul_one,
    Real.norm_of_nonneg (step_pos n).le,add_comm (step n • a) z] at b
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [diff,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (step_pos n)]
  rw [inv_mul_le_iff₀ (step_pos n),mul_comm]
  exact b

/-- C¹ regularity on an open set suffices for the local Sobolev
condition used by the analytic ring theorem. -/
theorem admissible_of_contDiffOn {D : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (c : ContDiffOn ℝ 1 f D) : Admissible D f := by
  refine ⟨c.continuousOn,Eventually.of_forall fun z hz =>
    (c.differentiableOn one_ne_zero z hz).differentiableAt (op.mem_nhds hz),?_⟩
  apply local_energy_of_cover op c.continuousOn
  intro x hx
  have d := c.continuousOn_fderiv_of_isOpen op le_rfl
  have e : ContinuousAt (fun z => ‖fderiv ℝ f z‖) x :=
    (d.continuousAt (op.mem_nhds hx)).norm
  let L : NNReal := ⟨‖fderiv ℝ f x‖+1,by positivity⟩
  have ev : ∀ᶠ z in 𝓝 x, z ∈ D ∧ ‖fderiv ℝ f z‖ < (L:ℝ) :=
    (op.eventually_mem hx).and (e.eventually (gt_mem_nhds (by change ‖fderiv ℝ f x‖ < ‖fderiv ℝ f x‖+1; linarith)))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp ev
  have sd : ball x r ⊆ D := fun z hz => (sub hz).1
  have df (z : ℂ) (hz : z ∈ ball x r) : DifferentiableAt ℝ f z :=
    (c.differentiableOn one_ne_zero z (sd hz)).differentiableAt (op.mem_nhds (sd hz))
  have lip : LipschitzOnWith L f (ball x r) :=
    (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le df
      (fun z hz => (sub hz).2.le)
  exact ⟨ball x r,isOpen_ball,mem_ball_self rp,sd,
    localEnergy_of_lipschitzOn isOpen_ball lip⟩

end Surface.Weyl

namespace Teichmuller.Gardiner
open Thurston Thurston.Sphere Surface.SphereQuadratic
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- Regularity required of an orientation-preserving C¹ diffeomorphism,
expressed in the preferred charts. Only the centered chart pair at each
point is used. The strict Wirtinger inequality is equivalent to positivity
of the real Jacobian. -/
def PositiveC1 (u : X ≃ₜ Z) : Prop :=
  ∀ x : X,
    let F := chartAt ℂ (u x) ∘ u ∘ (chartAt ℂ x).symm
    let z := chartAt ℂ x x
    ContDiffAt ℝ 1 F z ∧ ‖dbar (fderiv ℝ F z)‖ < ‖dz (fderiv ℝ F z)‖

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [SecondCountableTopology Z] [IsManifold 𝓘(ℂ) ω Z] in
/-- Strict inequality on a compact source gives finitely many chart
patches with one common bound strictly below one. -/
theorem uniform_smooth_patches [CompactSpace X] {u : X ≃ₜ Z} (h : PositiveC1 u) :
    ∃ (k : ℝ), 0 ≤ k ∧ k < 1 ∧
      ∀ x : X, ∃ i : X,
        x ∈ (chartAt ℂ i).source ∧ u x ∈ (chartAt ℂ (u i)).source ∧
        ContDiffAt ℝ 1 (chartAt ℂ (u i) ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) ∧
        bound k (chartAt ℂ (u i) ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) := by
  classical
  have patches (i : X) : ∃ (r : ℝ) (U : Set X), 0 ≤ r ∧ r < 1 ∧ IsOpen U ∧ i ∈ U ∧
      ∀ x ∈ U, x ∈ (chartAt ℂ i).source ∧ u x ∈ (chartAt ℂ (u i)).source ∧
        ContDiffAt ℝ 1 (chartAt ℂ (u i) ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) ∧
        bound r (chartAt ℂ (u i) ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) := by
    let a := chartAt ℂ i
    let b := chartAt ℂ (u i)
    let F := b ∘ u ∘ a.symm
    let z := a i
    have hd : ContDiffAt ℝ 1 F z := (h i).1
    have lt : ‖dbar (fderiv ℝ F z)‖ < ‖dz (fderiv ℝ F z)‖ := (h i).2
    have pos := (norm_nonneg _).trans_lt lt
    obtain ⟨r,rl,rh⟩ := exists_between ((div_lt_one pos).mpr lt)
    have rn := (div_nonneg (norm_nonneg _) pos.le).trans rl.le
    have rl' := (div_lt_iff₀ pos).mp rl
    have d := hd.continuousAt_fderiv one_ne_zero
    have da : Continuous (fun L : ℂ →L[ℝ] ℂ => ‖dbar L‖) := by
      unfold dbar
      fun_prop
    have db : Continuous (fun L : ℂ →L[ℝ] ℂ => ‖dz L‖) := by
      unfold dz
      fun_prop
    have ct : ContinuousAt (fun w => r * ‖dz (fderiv ℝ F w)‖ -
        ‖dbar (fderiv ℝ F w)‖) z :=
      (continuousAt_const.mul (db.continuousAt.comp d)).sub (da.continuousAt.comp d)
    have near : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 F w ∧
        ‖dbar (fderiv ℝ F w)‖ ≤ r * ‖dz (fderiv ℝ F w)‖ := by
      filter_upwards [hd.eventually (by norm_num),
        ct.eventually (lt_mem_nhds (sub_pos.mpr rl'))] with w c ineq
      exact ⟨c,(sub_pos.mp ineq).le⟩
    have ac := a.continuousAt (mem_chart_source ℂ i)
    have ev : ∀ᶠ x in 𝓝 i, x ∈ a.source ∧ u x ∈ b.source ∧
        ContDiffAt ℝ 1 F (a x) ∧ bound r F (a x) := by
      filter_upwards [a.open_source.eventually_mem (mem_chart_source ℂ i),
        u.continuous.continuousAt.eventually (b.open_source.eventually_mem (mem_chart_source ℂ (u i))),
        ac.eventually near] with x ax bx hx
      exact ⟨ax,bx,hx.1,hx.1.differentiableAt one_ne_zero,hx.2⟩
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp ev
    exact ⟨r,U,rn,rh,op,mem,sub⟩
  choose r U rn rl op mem good using patches
  obtain ⟨T,cov⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  have major : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ i ∈ T, r i ≤ k := by
    clear cov
    induction T using Finset.induction_on with
    | empty => exact ⟨0,le_rfl,zero_lt_one,by simp⟩
    | insert i T ni ih =>
      obtain ⟨k,kn,kl,le⟩ := ih
      refine ⟨max k (r i),kn.trans (le_max_left _ _),max_lt kl (rl i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_max_right _ _
      · exact (le j hj).trans (le_max_left _ _)
  obtain ⟨k,kn,kl,le⟩ := major
  refine ⟨k,kn,kl,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (cov (mem_univ x))
  obtain ⟨ax,bx,c,d,b⟩ := good i x hx
  exact ⟨i,ax,bx,c,d,b.trans (mul_le_mul_of_nonneg_right (le i hi) (norm_nonneg _))⟩


private theorem pull_coeff (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    dz (L.comp (scale a)) = dz L * a ∧ dbar (L.comp (scale a)) = dbar L * conj a := by
  let R (x : Y) := ((south x * a : ℂ) : Y)
  have d : Surface.SphereQuadratic.localDeriv R ((0 : ℂ) : Y) = a := by
    simp only [Surface.SphereQuadratic.localDeriv,R,chart_coe,
      south_symm,south_coe]
    simp
  have e := wirtinger_comp L R 0
  rw [AreaFormula.jac,d] at e
  exact e

private theorem push_coeff (L : ℂ →L[ℝ] ℂ) (b : ℂ) :
    dz ((scale b).comp L) = dz L * b ∧ dbar ((scale b).comp L) = dbar L * b := by
  have app (x : ℂ) : ((scale b).comp L) x = L x * b := rfl
  simp only [dz,dbar,app]
  constructor <;> ring


/-- Holomorphic precomposition is allowed to be branched or constant:
both Wirtinger coefficients then vanish at a critical point. -/
theorem smooth_bound_chain {a b F g : ℂ → ℂ} {z : ℂ} {k : ℝ}
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b (F (a z)))
    (c : ContDiffAt ℝ 1 F (a z)) (bd : bound k F (a z))
    (eq : g =ᶠ[𝓝 z] b ∘ F ∘ a) : ContDiffAt ℝ 1 g z ∧ bound k g z := by
  have ca : ContDiffAt ℝ 1 a z := (ha.contDiffAt (n := 1)).restrict_scalars ℝ
  have cb : ContDiffAt ℝ 1 b (F (a z)) := (hb.contDiffAt (n := 1)).restrict_scalars ℝ
  have cg : ContDiffAt ℝ 1 g z :=
    ((cb.comp z (c.comp z ca)).congr_of_eventuallyEq eq)
  have d₁ : HasFDerivAt a (scale (deriv a z)) z :=
    ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have d₂ : HasFDerivAt b (scale (deriv b (F (a z)))) (F (a z)) :=
    hb.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have der := (d₂.comp z (bd.1.hasFDerivAt.comp z d₁)).congr_of_eventuallyEq eq
  refine ⟨cg,der.differentiableAt,?_⟩
  rw [der.fderiv,(push_coeff _ _).1,(push_coeff _ _).2,
    (pull_coeff _ _).1,(pull_coeff _ _).2]
  simp only [norm_mul,Complex.norm_conj]
  calc
    ‖dbar (fderiv ℝ F (a z))‖ * ‖deriv a z‖ * ‖deriv b (F (a z))‖ ≤
        (k * ‖dz (fderiv ℝ F (a z))‖) * ‖deriv a z‖ * ‖deriv b (F (a z))‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bd.2 (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The chart bounds transfer to *all* holomorphic parameters, which
is the analytic QC criterion. The proof does not use an initial
geometric QC map. -/
theorem ringQC_of_positiveC1 [CompactSpace X] {u : X ≃ₜ Z} (h : PositiveC1 u) :
    ∃ K : ℝ, RingQC K u := by
  obtain ⟨k,kn,kl,patch⟩ := uniform_smooth_patches h
  let K := (1+k)/(1-k)
  have one : 1 ≤ K := (le_div_iff₀ (sub_pos.mpr kl)).mpr (by linarith)
  have kk : (K-1)/(K+1) = k := by
    dsimp [K]
    field_simp
    ring
  refine ⟨K,Quasiconformal.analytic_qc_implies_geometric ⟨one,?_⟩⟩
  intro D op _ p hp
  refine ⟨false,fun y => ?_⟩
  let T := D ∩ (u ∘ p) ⁻¹' (chartAt ℂ y).source
  let g := chartAt ℂ y ∘ u ∘ p
  have ot : IsOpen T := (u.continuous.comp_continuousOn hp.continuousOn).isOpen_inter_preimage
    op (chartAt ℂ y).open_source
  have all (z : ℂ) (hz : z ∈ T) : ContDiffAt ℝ 1 g z ∧ bound k g z := by
    obtain ⟨i,ai,bi,cf,bf⟩ := patch (p z)
    let A := chartAt ℂ i
    let B := chartAt ℂ (u i)
    let F := B ∘ u ∘ A.symm
    let a := A ∘ p
    let b := chartAt ℂ y ∘ B.symm
    have ha : AnalyticAt ℂ a z := by
      let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [op.eventually_mem hz.1,
        (hp.mdifferentiableAt (op.mem_nhds hz.1)).continuousAt.eventually
          (A.open_source.eventually_mem ai)] with w wd wa
      exact mdifferentiableAt_iff_differentiableAt.mp
        (((mdifferentiable_chart (I := 𝓘(ℂ)) i).mdifferentiableAt wa).comp w
          (hp.mdifferentiableAt (op.mem_nhds wd)))
    have hFa : F (a z) = B (u (p z)) := by
      change B (u (A.symm (A (p z)))) = _
      rw [A.left_inv ai]
    have hb : AnalyticAt ℂ b (F (a z)) := hFa ▸
      (Thurston.analyticInCharts (f := id) (p := u i) (q := y)
        (x := u (p z)) mdifferentiable_id bi hz.2)
    have near : ∀ᶠ w in 𝓝 z, p w ∈ A.source ∧ u (p w) ∈ B.source :=
      ((hp.mdifferentiableAt (op.mem_nhds hz.1)).continuousAt.eventually
        (A.open_source.eventually_mem ai)).and
        ((u.continuous.continuousAt.comp (hp.mdifferentiableAt (op.mem_nhds hz.1)).continuousAt).eventually
          (B.open_source.eventually_mem bi))
    have eq : g =ᶠ[𝓝 z] b ∘ F ∘ a := by
      filter_upwards [near] with w hw
      change chartAt ℂ y (u (p w)) = chartAt ℂ y (B.symm (B (u (A.symm (A (p w))))))
      rw [A.left_inv hw.1,B.left_inv hw.2]
    exact smooth_bound_chain ha hb cf bf eq
  have c : ContDiffOn ℝ 1 g T := fun z hz => (all z hz).1.contDiffWithinAt
  change AnalyticPatch ((K-1)/(K+1)) T g
  rw [kk]
  exact ⟨(admissible_of_contDiffOn ot c).sobolev ot,Eventually.of_forall fun z hz => (all z hz).2⟩


attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

/-- An orientation-preserving C¹ representative of the relative
marking class supplies the initial QC representative needed by Gardiner.
The purely topological smoothing step is separate. -/
theorem initial_qc_of_positiveC1 (u : M.X ≃ₜ N.X) (c : PositiveC1 u)
    (iso : SurfaceIsotopicRel (M.f.trans u).toContinuousMap N.f.toContinuousMap P) :
    ∃ K : ℝ, RepresentsQC M N K := by
  let : CompactSpace M.X := M.f.compactSpace
  obtain ⟨K,q⟩ := ringQC_of_positiveC1 c
  exact ⟨K,u,q,Teichmuller.Hubbard.orientation_of_isotopic iso N.orientation,iso⟩

end Teichmuller.Gardiner
end
