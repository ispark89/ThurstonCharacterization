/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.AnalyticFilling
public import Foundations.TeichmullerSpaces.Gardiner.CompactEmbedding
public import Foundations.TeichmullerSpaces.Gardiner.LaurentTrace
public import Foundations.TeichmullerSpaces.Gardiner.TraceInterpolation

@[expose] public section
open Set Filter Metric Topology Function Surface Surface.Disk Thurston
open scoped unitInterval Real
noncomputable section
namespace Teichmuller.Gardiner

/-! # Filling a C¹ boundary germ on a Euclidean disk

Interpolate the boundary trace to a Laurent polynomial. An ambient
positive C¹ change of target makes that trace analytic on a collar.
After analytic filling undo the change of target. -/

private theorem analytic_collar (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : sphere (0:ℂ) 1 ⊆ e.source)
    (pos : ∀ w ∈ sphere (0:ℂ) 1, ChartPositive e w) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ x, ChartPositive g x) ∧
      ∀ x ∈ sphere (0:ℂ) 1, AnalyticAt ℂ (g ∘ e) x := by
  obtain ⟨ε,he,ok⟩ := trace_interpolation e sub pos
  obtain ⟨p,hp⟩ := laurent_trace_approximation e (fun w hw => (pos w hw).1) he
  let A := {w | ContDiffAt ℝ 1 (⇑e) w ∧ ContDiffAt ℝ 1 p w}
  let F (t : I) (w : ℂ) := e w + t.val • (p w - e w)
  have inc : sphere (0:ℂ) 1 ⊆ interior A := by
    intro w hw
    exact mem_interior_iff_mem_nhds.mpr (((pos w hw).1.eventually (by norm_num)).and
      ((((hp w hw).1.contDiffAt (n:=1)).restrict_scalars ℝ).eventually (by norm_num)))
  have reg (t : I) (x : ℂ) (hx : x ∈ interior A) : ContDiffAt ℝ 1 (F t) x := by
    obtain ⟨a,b⟩ := interior_subset hx
    exact a.add ((b.sub a).const_smul t.val)

  have c : ContinuousOn (fun p : I × ℂ => F p.1 p.2) (univ ×ˢ interior A) := by
    have ce : ContinuousOn (⇑e) (interior A) := fun x hx =>
      (interior_subset hx).1.continuousAt.continuousWithinAt
    have cp : ContinuousOn p (interior A) := fun x hx =>
      (interior_subset hx).2.continuousAt.continuousWithinAt
    have se := ce.comp (continuous_snd.continuousOn (s := (univ : Set I) ×ˢ interior A))
      (fun x hx => hx.2)
    have sp := cp.comp (continuous_snd.continuousOn (s := (univ : Set I) ×ˢ interior A))
      (fun x hx => hx.2)
    exact se.add ((continuous_subtypeVal.comp continuous_fst).continuousOn.smul (sp.sub se))
  have d : ContinuousOn (fun p : I × ℂ => fderiv ℝ (F p.1) p.2) (univ ×ˢ interior A) := by
    have ce : ContinuousOn (fderiv ℝ (⇑e)) (interior A) := fun x hx =>
      ((interior_subset hx).1.continuousAt_fderiv one_ne_zero).continuousWithinAt
    have cp : ContinuousOn (fderiv ℝ p) (interior A) := fun x hx =>
      ((interior_subset hx).2.continuousAt_fderiv one_ne_zero).continuousWithinAt
    have se := ce.comp (continuous_snd.continuousOn (s := (univ : Set I) ×ˢ interior A))
      (fun x hx => hx.2)
    have sp := cp.comp (continuous_snd.continuousOn (s := (univ : Set I) ×ˢ interior A))
      (fun x hx => hx.2)
    apply (se.add (((continuous_subtypeVal (p := fun r : ℝ => r ∈ I)).comp
      continuous_fst).continuousOn.smul (sp.sub se))).congr
    rintro ⟨t,x⟩ ⟨_,hx⟩
    obtain ⟨a,b⟩ := interior_subset hx
    have da := a.differentiableAt one_ne_zero
    have db := b.differentiableAt one_ne_zero
    change fderiv ℝ (⇑e + t.val • (p - ⇑e)) x = fderiv ℝ (⇑e) x + t.val • (fderiv ℝ p x - fderiv ℝ (⇑e) x)
    rw [fderiv_add da ((db.sub da).const_smul t.val),
      fderiv_const_smul (db.sub da),fderiv_sub db da]
  obtain ⟨g,hg,_,h⟩ := compact_isotopy_extension F isOpen_interior (isCompact_sphere _ _) inc
    isOpen_univ (fun _ _ _ => mem_univ _) (fun t => (ok p hp t).2) (fun t => (ok p hp t).1)
    reg c d
  refine ⟨g,hg,fun w hw => (hp w hw).1.congr ?_⟩
  have h0 : F 0 = ⇑e := by ext; simp [F]
  have h1 : F 1 = p := by ext; simp [F]
  simpa only [h0,h1] using (h w hw).symm

theorem unit_smooth_filling (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : closedBall (0:ℂ) 1 ⊆ e.source)
    (pos : ∀ x ∈ sphere (0:ℂ) 1, ChartPositive e x) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ x ∉ ball (0:ℂ) 1, f x = x) ∧
      ∀ x ∈ closedBall (0:ℂ) 1, ChartPositive (e ∘ f) x := by
  obtain ⟨g,hg,a⟩ := analytic_collar e (sphere_subset_closedBall.trans sub) pos
  obtain ⟨f,off,_,good⟩ := analytic_filling (e.trans g.toOpenPartialHomeomorph)
    (fun _ hx => ⟨sub hx,mem_univ _⟩) a
  refine ⟨f,off,fun x hx => ?_⟩
  have inv := (hg (e (f x))).localInverse (g := ⇑g.symm)
    (Eventually.of_forall g.symm_apply_apply)
  apply (inv.comp (f := (⇑g ∘ ⇑e) ∘ ⇑f) (good x hx)).congr
  exact Eventually.of_forall fun w => (g.symm_apply_apply (e (f w))).symm


/-- A positive C¹ germ along a round circle extends across the disk by
a correction supported inside, without changing the old values outside. -/
theorem smooth_filling (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {s : ℝ}
    (hs : 0 < s) (sub : closedBall z s ⊆ e.source)
    (pos : ∀ x ∈ sphere z s, ChartPositive e x) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ x ∉ ball z s, f x = x) ∧
      ∀ x ∈ closedBall z s, ChartPositive (e ∘ f) x := by
  let a := (Homeomorph.mulRight₀ (s:ℂ) (by exact_mod_cast hs.ne')).trans (Homeomorph.addRight z)
  have da (w : ℂ) : dist (a w) z = ‖w‖ * s := by
    change dist (w * (s:ℂ) + z) z = _
    rw [dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have pa (w : ℂ) : ChartPositive a w := by
    refine ChartPositive.of_analytic ?_ univ_mem a.injective.injOn
    change AnalyticAt ℂ (fun w => w * (s:ℂ) + z) w
    fun_prop
  have inc : closedBall (0:ℂ) 1 ⊆ (a.toOpenPartialHomeomorph.trans e).source := by
    intro w hw
    exact ⟨mem_univ _,sub (mem_closedBall.mpr ((da w).trans_le
      (mul_le_of_le_one_left hs.le (mem_closedBall_zero_iff.mp hw))))⟩
  have p (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) :
      ChartPositive (a.toOpenPartialHomeomorph.trans e) w := by
    have ha : a w ∈ sphere z s := by
      rw [mem_sphere,da,mem_sphere_zero_iff_norm.mp hw,one_mul]
    exact (pos (a w) ha).comp (pa w)
  obtain ⟨f,off,reg⟩ := unit_smooth_filling _ inc p
  refine ⟨(a.symm.trans f).trans a,?_,?_⟩
  · intro x hx
    obtain ⟨w,rfl⟩ := a.surjective x
    have out : w ∉ ball (0:ℂ) 1 := fun h => hx (mem_ball.mpr ((da w).trans_lt
      (mul_lt_of_lt_one_left hs (mem_ball_zero_iff.mp h))))
    change a (f (a.symm (a w))) = a w
    rw [a.symm_apply_apply,off w out]
  · intro x hx
    obtain ⟨w,rfl⟩ := a.surjective x
    have hw : w ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall,da] at hx
      exact mem_closedBall_zero_iff.mpr ((mul_le_mul_iff_left₀ hs).mp (by rwa [one_mul]))
    have ip := (pa w).localInverse (g := ⇑a.symm) (Eventually.of_forall a.symm_apply_apply)
    have t := reg w hw
    rw [← a.symm_apply_apply w] at t
    exact t.comp ip

end Teichmuller.Gardiner
end
