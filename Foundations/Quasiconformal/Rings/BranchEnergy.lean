/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.PatchCore
public import Foundations.Quasiconformal.Tensor.LocalAdmissible

@[expose] public section
open Set Filter Topology MeasureTheory Metric
open Surface Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
noncomputable section
namespace Quasiconformal.Rings.Branch

variable {D s : Set ℂ} {u v : ℂ → ℂ} {a z : ℂ} {n : ℕ}

private theorem shift_dist (ha : ‖a‖ = 1) (z : ℂ) (n : ℕ) :
    dist (z + step n • a) z = step n := by
  rw [add_comm, dist_add_self_left, norm_smul, ha, mul_one, Real.norm_of_nonneg (step_pos n).le]

private theorem shifted (cp : IsCompact s) (sub : s ⊆ D) (op : IsOpen D) (ha : ‖a‖ = 1) :
    ∃ t : Set ℂ, IsCompact t ∧ s ⊆ t ∧ t ⊆ D ∧
      ∀ᶠ n in atTop, ∀ z ∈ s, z + step n • a ∈ t := by
  obtain ⟨δ,d,inc⟩ := cp.exists_cthickening_subset_open op sub
  refine ⟨cthickening δ s,cp.cthickening,self_subset_cthickening _,inc,?_⟩
  filter_upwards [step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds d)]
    with n hn
  exact fun z hz => mem_cthickening_of_dist_le _ z _ s hz ((shift_dist ha z n).le.trans hn.le)

private theorem diff_on (cu : ContinuousOn u D) (sub : s ⊆ D)
    (shift : ∀ z ∈ s, z + step n • a ∈ D) : ContinuousOn (diff u a n) s :=
  ((cu.comp (continuous_id.add continuous_const).continuousOn shift).sub (cu.mono sub)).const_mul _

private theorem diff_sq (cu : ContinuousOn u D) (cp : IsCompact s) (sub : s ⊆ D)
    (shift : ∀ z ∈ s, z + step n • a ∈ D) :
    Integrable (fun z => ‖diff u a n z‖ ^ 2) (volume.restrict s) :=
  ((diff_on cu sub shift).norm.pow 2).integrableOn_compact cp


private theorem comp_energy (op : IsOpen D) (hu : Admissible D u)
    {φ : ℂ → ℂ} {L : NNReal} (lip : LipschitzOnWith L φ (u '' D))
    (c : ContinuousOn (φ ∘ u) D) : LocalEnergy D (φ ∘ u) := by
  intro s cp sub a ha
  obtain ⟨t,ct,st,td,ev⟩ := shifted cp sub op ha
  obtain ⟨C,bd⟩ := hu.2.2 s cp sub a ha
  refine ⟨(L:ℝ)^2 * C,?_⟩
  filter_upwards [ev,bd] with n sh hn
  have inc := fun z (h : z ∈ s) => td (sh z h)
  have ei := diff_sq hu.1 cp sub inc
  have ci := diff_sq c cp sub inc
  apply le_trans (integral_mono_ae ci (ei.const_mul ((L:ℝ)^2)) ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  · filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
    have l := lip.dist_le_mul _ (mem_image_of_mem u (td (sh z hz))) _ (mem_image_of_mem u (td (st hz)))
    rw [dist_eq_norm,dist_eq_norm] at l
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simp only [diff,Function.comp_apply,norm_mul]
    rw [mul_left_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_left l (norm_nonneg _)

variable {k : ℝ} {f : ℂ → ℂ}

/-- A continuous analytic patch on a punctured neighbourhood has finite
energy near the centre. Straighten first, then remove the isolated point. -/
theorem fill_energy (o : IsOpen D) (cf : ContinuousOn f D) (x : ℂ) (hx : x ∈ D)
    (hk : 0 ≤ k) (lt : k < 1) (h : AnalyticPatch k (D \ {x}) f) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ LocalEnergy U f := by
  have op : IsOpen (D \ {x}) := o.sdiff isClosed_singleton
  obtain ⟨μ,le,b⟩ := h.coefficient op hk lt
  let ν : Disk := ⟨μ,mem_ball_zero_iff.mpr (le.trans_lt lt)⟩
  let g := planeSolution ν
  let w := f ∘ g.symm
  have d := h.straighten op (cf.mono sdiff_subset) ν
    (b.mono fun z hz m => (hz m).2)
  have n : g '' D ∈ 𝓝 (g x) := (g.isOpenMap _ o).mem_nhds (mem_image_of_mem _ hx)
  have cw : ContinuousAt w (g x) := by
    apply ContinuousAt.comp _ g.symm.continuous.continuousAt
    rw [g.symm_apply_apply]
    exact cf.continuousAt (o.mem_nhds hx)
  have hol : DifferentiableOn ℂ w (g '' D) := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff n).mp
    refine ⟨?_,cw⟩
    rintro _ ⟨⟨y,hy,rfl⟩,ne⟩
    exact (d y ⟨hy,fun e => ne (congrArg g (show y = x from e))⟩).differentiableWithinAt
  obtain ⟨L,V,nv,lip⟩ := (hol.analyticAt n).contDiffAt (n := 1) |>.exists_lipschitzOnWith
  obtain ⟨U,sub,ou,xu⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds hx)
    (g.continuous.continuousAt.preimage_mem_nhds nv))
  have inc : U ⊆ D := fun _ h => (sub h).1
  obtain ⟨K,r,c,i⟩ := plane_patch ν (D := U) differentiableOn_id (injOn_id _)
  have ad : Admissible U g := r.admissible ou c i
  have eq : w ∘ g = f := by ext z; simp [w]
  refine ⟨U,ou,xu,inc,?_⟩
  have t := comp_energy ou ad (lip.mono (show g '' U ⊆ V from
    image_subset_iff.mpr fun _ h => (sub h).2)) (eq.symm ▸ cf.mono inc : ContinuousOn (w ∘ g) U)
  rwa [eq] at t

/-- The punctured neighbourhoods may have different radii and coefficients. -/
theorem extend_patch (o : IsOpen D) (cf : ContinuousOn f D) (hk : 0 ≤ k) (lt : k < 1)
    (h : ∀ x ∈ D, ∀ᶠ y in 𝓝[≠] x, ∃ V, IsOpen V ∧ y ∈ V ∧
      Admissible V f ∧ ∀ᵐ z, z ∈ V → bound k f z) : AnalyticPatch k D f := by
  have loc (x : ℂ) (hx : x ∈ D) : ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧
      Admissible V f ∧ ∀ᵐ z, z ∈ V → bound k f z := by
    obtain ⟨U,sub,ou,xu⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (o.mem_nhds hx) (eventually_nhdsWithin_iff.mp (h x hx)))
    have inc : U ⊆ D := fun _ t => (sub t).1
    have op : IsOpen (U \ {x}) := ou.sdiff isClosed_singleton
    obtain ⟨a,b⟩ := admissible_of_local_bound (k := k) (f := f) op (by
      intro y hy
      obtain ⟨V,v,m,d,r⟩ := (sub hy.1).2 hy.2
      refine ⟨V ∩ (U \ {x}),v.inter op,⟨m,hy⟩,inter_subset_right,?_,?_⟩
      · exact ⟨d.1.mono inter_subset_left,d.2.1.mono fun _ t l => t l.1,
          fun s cp i => d.2.2 s cp (i.trans inter_subset_left)⟩
      · exact r.mono fun _ t l => t l.1)
    have ap : AnalyticPatch k (U \ {x}) f :=
      ⟨a.sobolev op,(a.2.1.and b).mono fun z t m => ⟨t.1 m,t.2 m⟩⟩
    obtain ⟨V,v,m,i,e⟩ := fill_energy ou (cf.mono inc) x xu hk lt ap
    have t : ∀ᵐ z, z ∈ V → bound k f z := by
      filter_upwards [ap.2,volume.ae_ne x] with z l ne mz
      exact l ⟨i mz,ne⟩
    exact ⟨V,v,m,i.trans inc,⟨cf.mono (i.trans inc),t.mono fun _ l mz => (l mz).1,e⟩,t⟩
  obtain ⟨a,b⟩ := admissible_of_local_bound o loc
  exact ⟨a.sobolev o,(a.2.1.and b).mono fun z t m => ⟨t.1 m,t.2 m⟩⟩

end Quasiconformal.Rings.Branch
end
