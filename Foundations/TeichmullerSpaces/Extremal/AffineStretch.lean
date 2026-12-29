/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SharpDilatation
public import Foundations.Quasiconformal.Weyl.SurfaceSobolev

@[expose] public section
open RiemannSurface.Cylinders Surface Surface.FiniteType
/-! # Distortion of a stretch in flat coordinates

No QC assumption is made at the exceptional points. On the regular locus,
integration of the chartwise Beltrami ratio reduces the map to a holomorphic
one. The finite set is then removable, by continuity. -/
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Extremal
open Surface.Beltrami Weyl
open Quasiconformal.Tensor (bound scale PatchBound)

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {A B : ℝ} {g : X ≃ₜ Z}

/-- Diagonal real stretch with the prescribed horizontal and vertical factors. -/
def stretch (A B : ℝ) : ℂ →L[ℝ] ℂ :=
  scale (((A+B)/2 : ℝ) : ℂ) + (scale (((A-B)/2 : ℝ) : ℂ)).comp conjCLE.toContinuousLinearMap

theorem stretch_apply (A B : ℝ) (z : ℂ) :
    stretch A B z = (A * z.re : ℝ) + (B * z.im : ℝ) * I := by
  change z * (((A+B)/2 : ℝ) : ℂ) + conj z * (((A-B)/2 : ℝ) : ℂ) = _
  apply Complex.ext <;> simp <;> ring

/-- Outside a finite exceptional set, every univalent parameter and
target chart exhibits the same stretch up to analytic germs. -/
def AffineStretch (A B : ℝ) (g : X ≃ₜ Z) : Prop :=
  ∃ E : Set X, E.Finite ∧ ∀ (D : Set ℂ), IsOpen D → ∀ (p : ℂ → X),
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D → InjOn p D → ∀ z ∈ D, p z ∉ E →
    ∀ y : Z, g (p z) ∈ (chartAt ℂ y).source →
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u z ∧ AnalyticAt ℂ v (stretch A B (u z)) ∧
      chartAt ℂ y ∘ g ∘ p =ᶠ[𝓝 z] v ∘ stretch A B ∘ u

private theorem local_bound {z : ℂ} {f u v : ℂ → ℂ} (bp : 0 < B) (le : B ≤ A)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v (stretch A B (u z)))
    (e : f =ᶠ[𝓝 z] v ∘ stretch A B ∘ u) :
    ContDiffAt ℝ 1 f z ∧ bound ((A-B)/(A+B)) f z := by
  let a := deriv u z
  let b := deriv v (stretch A B (u z))
  let T := (scale b).comp ((stretch A B).comp (scale a))
  have du : HasFDerivAt u (scale a) z :=
    hu.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have dv : HasFDerivAt v (scale b) (stretch A B (u z)) :=
    hv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have df : HasFDerivAt f T z := (dv.comp z
    ((stretch A B).hasFDerivAt.comp z du)).congr_of_eventuallyEq e
  have app (x : ℂ) : T x =
      (x * a * (((A+B)/2 : ℝ) : ℂ) + conj (x * a) * (((A-B)/2 : ℝ) : ℂ)) * b := rfl
  have part : dz T = a * (((A+B)/2 : ℝ) : ℂ) * b ∧
      dbar T = conj a * (((A-B)/2 : ℝ) : ℂ) * b := by
    simp only [dz,dbar,app,map_mul,conj_I,one_mul]
    constructor <;> ring_nf <;> simp [I_sq] <;> ring
  refine ⟨?_,df.differentiableAt,?_⟩
  · have d₁ : ContDiffAt ℝ 1 u z := hu.contDiffAt.restrict_scalars ℝ
    have d₂ : ContDiffAt ℝ 1 v (stretch A B (u z)) := hv.contDiffAt.restrict_scalars ℝ
    exact (d₂.comp z ((stretch A B).contDiff.contDiffAt.comp z d₁)).congr_of_eventuallyEq e
  · rw [df.fderiv,part.1,part.2]
    simp only [norm_mul,norm_conj,norm_real,Real.norm_of_nonneg
      (show 0 ≤ (A+B)/2 by linarith), Real.norm_of_nonneg (show 0 ≤ (A-B)/2 by linarith)]
    apply le_of_eq
    have p : A+B ≠ 0 := by linarith
    field_simp

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
private theorem finite_bad {D : Set ℂ} {p : ℂ → X} {E : Set X} (ip : InjOn p D)
    (fe : E.Finite) : (D ∩ p ⁻¹' E).Finite :=
  (fe.subset (show p '' (D ∩ p ⁻¹' E) ⊆ E from by
    rintro _ ⟨_,hz,rfl⟩
    exact hz.2)).of_finite_image (ip.mono inter_subset_left)

theorem AffineStretch.patch_bound (h : AffineStretch A B g) (bp : 0 < B) (le : B ≤ A) :
    PatchBound ((A-B)/(A+B)) g := by
  obtain ⟨E,fe,loc⟩ := h
  intro D op p dp ip y ran
  have good : ∀ᵐ z : ℂ, z ∉ D ∩ p ⁻¹' E := by
    rw [ae_iff]
    simp only [not_not]
    exact (finite_bad ip fe).measure_zero volume
  filter_upwards [good] with z hz zd
  obtain ⟨_,_,hu,hv,e⟩ := loc D op p dp ip z zd (fun m => hz ⟨zd,m⟩) y (ran z zd)
  exact (local_bound bp le hu hv e).2

private theorem bounds (bp : 0 < B) (le : B ≤ A) :
    0 ≤ (A-B)/(A+B) ∧ (A-B)/(A+B) < 1 := by
  have p : 0 < A+B := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr le) p.le,(div_lt_iff₀ p).mpr (by linarith)⟩

theorem AffineStretch.ring_of_qualitative [T2Space X] [SecondCountableTopology X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [SecondCountableTopology Z] [IsManifold 𝓘(ℂ) ω Z]
    (h : AffineStretch A B g) (bp : 0 < B) (le : B ≤ A)
    (qual : ∃ K, RingQC K g) : RingQC (A/B) g := by
  obtain ⟨kn,kl⟩ := bounds bp le
  have eq : (1 + (A-B)/(A+B))/(1 - (A-B)/(A+B)) = A/B := by
    have p : A+B ≠ 0 := by linarith
    rw [div_eq_div_iff (by linarith : 1 - (A-B)/(A+B) ≠ 0) bp.ne']
    field_simp
    ring
  rw [← eq]
  exact (h.patch_bound bp le).ring qual kn kl

open Metric

/-- Smoothness on an open patch controls the required difference energy
on each compact subset, without any extension across its boundary. -/
private theorem smooth_patch {D : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (h : ∀ z ∈ D, ContDiffAt ℝ 1 f z) : Admissible D f := by
  refine ⟨fun z hz => (h z hz).continuousAt.continuousWithinAt,
    Eventually.of_forall fun z hz => (h z hz).differentiableAt one_ne_zero,?_⟩
  intro s cs sd a ha
  obtain ⟨δ,d,inc⟩ := cs.exists_cthickening_subset_open op sd
  let t := cthickening δ s
  have loc : LocallyLipschitzOn t f := by
    intro x hx
    obtain ⟨K,U,mem,lip⟩ := (h x (inc hx)).exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds mem,lip⟩
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cs.cthickening loc
  refine ⟨(∫ _ : ℂ in s, (L : ℝ)^2),?_⟩
  filter_upwards [step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds d)]
    with n hn
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (integrableOn_const cs.measure_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem cs.measurableSet] with z hz
  have e : dist (z + step n • a) z = step n := by
    rw [add_comm,dist_add_self_left,norm_smul,ha,mul_one,Real.norm_of_nonneg (step_pos n).le]
  have mem : z + step n • a ∈ t := mem_cthickening_of_dist_le _ z _ _ hz (e.le.trans hn.le)
  have bd := lip.dist_le_mul _ mem _ (self_subset_cthickening s hz)
  rw [e,dist_eq_norm,mul_comm] at bd
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [Weyl.diff,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg (step_pos n).le]
  exact (inv_mul_le_iff₀ (step_pos n)).mpr bd

private theorem analytic_ratio {D : Set ℂ} {f : ℂ → ℂ} {k : ℝ}
    (op : IsOpen D) (hf : Admissible D f) (kn : 0 ≤ k) (kl : k < 1)
    (bd : ∀ z ∈ D, bound k f z) :
    ∃ μ : Coeff, ‖μ‖ ≤ k ∧ ∀ᵐ z : ℂ, z ∈ D →
      μ z = dbar (fderiv ℝ f z) / dz (fderiv ℝ f z) ∧
      dbar (fderiv ℝ f z) = μ z * dz (fderiv ℝ f z) := by
  obtain ⟨μ,m,r⟩ := (hf.sobolev op).ratio op kn kl (Eventually.of_forall fun z hz => (bd z hz).2)
  refine ⟨μ.val,m,?_⟩
  filter_upwards [r] with z eq hz
  have e : μ.val z = dbar (fderiv ℝ f z) / dz (fderiv ℝ f z) := eq hz
  refine ⟨e,?_⟩
  by_cases zero : dz (fderiv ℝ f z) = 0
  · have h := (bd z hz).2
    rw [zero,norm_zero,mul_zero] at h
    rw [zero,mul_zero]
    exact norm_le_zero_iff.mp h
  rw [e,div_mul_cancel₀ _ zero]

private theorem straighten_regular {D : Set ℂ} {f : ℂ → ℂ} (op : IsOpen D)
    (hf : Admissible D f) (ν : Disk)
    (eq : ∀ᵐ z : ℂ, z ∈ D → dbar (fderiv ℝ f z) = ν.val z * dz (fderiv ℝ f z)) :
    ∀ z ∈ D, DifferentiableAt ℂ (f ∘ (planeSolution ν).symm) (planeSolution ν z) := by
  let u := planeSolution ν
  obtain ⟨_,q,c,i⟩ := plane_patch ν (D := D) differentiableOn_id (injOn_id _)
  apply factor op hf (q.admissible op c i) u.injective.injOn (fun o _ => u.isOpenMap _ o)
    (w := f ∘ u.symm) (by intro z _; simp [u]) (μ := ν.val)
  filter_upwards [eq,ae_bound ν.val,(solves ν).2] with z a b d hz
  exact ⟨b.trans_lt (mem_ball_zero_iff.mp ν.property),a hz,d.2⟩

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z]

/-- The exceptional points disappear after straightening the regular
locus, by removability in the plane of the integrated coefficient. -/
theorem AffineStretch.qualitative (h : AffineStretch A B g) (bp : 0 < B) (le : B ≤ A) :
    ∃ K, RingQC K g := by
  obtain ⟨E,fe,loc⟩ := h
  obtain ⟨kn,kl⟩ := bounds bp le
  apply ring_of_patches kl
  intro D op _ p dp ip
  let f := g ∘ p
  let T := D ∩ p ⁻¹' E
  have ft : T.Finite := finite_bad ip fe
  have c : ContinuousOn f D := g.continuous.comp_continuousOn dp.continuousOn
  let V (y : Z) := (D \ T) ∩ f ⁻¹' (chartAt ℂ y).source
  let P (y : Z) := chartAt ℂ y ∘ f
  have o (y : Z) : IsOpen (V y) :=
    (c.mono sdiff_subset).isOpen_inter_preimage (op.sdiff ft.isClosed) (chartAt ℂ y).open_source
  have info (y : Z) (z : ℂ) (hz : z ∈ V y) :
      ContDiffAt ℝ 1 (P y) z ∧ bound ((A-B)/(A+B)) (P y) z := by
    obtain ⟨_,_,hu,hv,e⟩ := loc D op p dp ip z hz.1.1 (fun he => hz.1.2 ⟨hz.1.1,he⟩) y hz.2
    exact local_bound bp le hu hv e
  have reg (y : Z) : Admissible (V y) (P y) :=
    smooth_patch (o y) fun z hz => (info y z hz).1
  choose r small eq using fun y =>
    analytic_ratio (o y) (reg y) kn kl (fun z hz => (info y z hz).2)
  obtain ⟨μ,lm,join⟩ := glue_coefficient o kn kl small (by
    intro i j
    filter_upwards [eq i,eq j] with z a d hi hj
    rw [(a hi).1,(d hj).1]
    exact chart_ratio (c.continuousAt (op.mem_nhds hi.1.1)) false i j hi.2 hj.2
      (info i z hi).2.1 (info j z hj).2.1)
  refine ⟨false,μ.val,lm,?_⟩
  intro ν extn
  let w := planeSolution ν
  let F := f ∘ w.symm
  have cw : ContinuousOn F (w '' D) := c.comp w.symm.continuous.continuousOn (by
    rintro _ ⟨x,hx,rfl⟩
    rwa [Homeomorph.symm_apply_apply])
  have ow : IsOpen (w '' D) := w.isOpenMap _ op
  have good : ∀ y ∈ w '' D, y ∉ w '' T → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y := by
    rintro _ ⟨x,hx,rfl⟩ tx
    have mem : x ∈ V (f x) := ⟨⟨hx,fun ht => tx ⟨x,ht,rfl⟩⟩,mem_chart_source _ _⟩
    have m : F (w x) ∈ (chartAt ℂ (f x)).source := by
      simp only [F,Function.comp_apply,Homeomorph.symm_apply_apply]
      exact mem_chart_source _ _
    have dx := straighten_regular (o (f x)) (reg (f x)) ν (by
      filter_upwards [extn,join (f x),eq (f x)] with z a d l hz
      rw [a hz.1.1,d hz]
      exact (l hz).2) x mem
    exact (inCharts (f := F) (p := w x) (mem_chart_source _ _) m).mpr
      ⟨cw.continuousAt (ow.mem_nhds ⟨x,hx,rfl⟩),dx⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) F _ (w x)
  have nh := ow.mem_nhds (mem_image_of_mem w hx)
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply removable_at (cw.continuousAt nh)
  filter_upwards [mem_nhdsWithin_of_mem_nhds nh,
    ((ft.image w).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite (w x)))]
    with y hy ty
  exact good y hy ty

/-- A stretch in flat coordinates has sharp geometric bound A/B. -/
theorem AffineStretch.ring [SecondCountableTopology X] [SecondCountableTopology Z]
    (h : AffineStretch A B g) (bp : 0 < B) (le : B ≤ A) : RingQC (A/B) g :=
  h.ring_of_qualitative bp le (h.qualitative bp le)

omit [T2Space X] [T2Space Z] in
/-- It suffices to verify the stretch in one pair of charts at each
ordinary point. Both changes of parameter are absorbed in the germs. -/
theorem AffineStretch.of_charts {E : Set X} (fe : E.Finite)
    (loc : ∀ x ∉ E, ∃ u v : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧
      AnalyticAt ℂ v (stretch A B (u (chartAt ℂ x x))) ∧
      chartAt ℂ (g x) ∘ g ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] v ∘ stretch A B ∘ u) :
    AffineStretch A B g := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  refine ⟨E,fe,?_⟩
  intro D op p dp _ z hz he y hy
  let x := p z
  let a := chartAt ℂ x
  let b := chartAt ℂ (g x)
  let c := chartAt ℂ y
  let q := a ∘ p
  let r := c ∘ b.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : g x ∈ b.source := mem_chart_source _ _
  obtain ⟨u,v,du,dv,e⟩ := loc x he
  have cp := dp.continuousOn.continuousAt (op.mem_nhds hz)
  have av : ∀ᶠ t in 𝓝 z, p t ∈ a.source := cp.eventually (a.open_source.mem_nhds ax)
  have dq : AnalyticAt ℂ q z := by
    apply analyticAt_of_eventually_diff
    filter_upwards [op.mem_nhds hz,av] with t ht at'
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ)) x).mdifferentiableAt at').comp t
        (dp.mdifferentiableAt (op.mem_nhds ht)))
  have dr : AnalyticAt ℂ r (b (g x)) :=
    analyticInCharts (f := id) (p := g x) (q := y) (x := g x) mdifferentiable_id bx hy
  have center : b (g x) = v (stretch A B (u (q z))) := by
    have h : b (g (a.symm (a x))) = v (stretch A B (u (q z))) := e.self_of_nhds
    rwa [a.left_inv ax] at h
  rw [center] at dr
  refine ⟨u ∘ q,r ∘ v,du.comp (f := q) dq,dr.comp dv,?_⟩
  have bv : ∀ᶠ t in 𝓝 z, g (p t) ∈ b.source :=
    (g.continuous.continuousAt.comp cp).eventually (b.open_source.mem_nhds bx)
  filter_upwards [av,bv,dq.continuousAt.eventually e] with t at' bt h
  have eq : b (g (a.symm (a (p t)))) = v (stretch A B (u (q t))) := h
  rw [a.left_inv at'] at eq
  change c (g (p t)) = c (b.symm (v (stretch A B (u (q t)))))
  rw [← eq,b.left_inv bt]

end Teichmuller.Extremal
end
