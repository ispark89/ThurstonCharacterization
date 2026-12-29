/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.SimpleCurves

/-! # Orientation of a lifted reparametrization

An angular change of parameter between two embedded loops with the
same image has degree +1 or -1. A homotopy excluding reversal forces
the first sign. -/
@[expose] public section
open Set Function Surface Thurston Topology
open scoped unitInterval
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {f g : ℝ → S}

theorem no_reverse_image (a : S ≃ₜ T)
    (n : ¬ Move ∅ f (fun t => f (-t))) :
    ¬ Move ∅ (a ∘ f) (fun t => (a ∘ f) (-t)) := by
  rintro ⟨H,_,p,v,w⟩
  apply n
  refine ⟨⟨a.symm ∘ H,a.symm.continuous.comp H.continuous⟩,fun _ m => m,
    fun t => congrArg a.symm (p t),?_,?_⟩
  · intro s
    exact (congrArg a.symm (v s)).trans (a.symm_apply_apply _)
  · intro s
    exact (congrArg a.symm (w s)).trans (a.symm_apply_apply _)

theorem change_param [T2Space S] (hf : Simple f) (hg : Simple g)
    (same : range f = range g) (m : Move ∅ f g)
    (n : ¬ Move ∅ f (fun t => f (-t))) :
    ∃ u : ℝ → ℝ, StrictMono u ∧ Continuous u ∧ (∀ t, u (t+1) = u t + 1) ∧
      ∀ t, g t = f (u t) := by
  obtain ⟨u,ε,sign,hu,he⟩ := hg.reparam hf same.symm
  have plus : ε = 1 := by
    rcases sign with ok|rfl
    · exact ok
    exfalso
    apply n
    apply m.trans
    let V (z : I × I) := (1-z.1.val) * u z.2 + z.1.val * (-z.2.val)
    refine ⟨⟨f ∘ V,hf.cont.comp (by unfold V; fun_prop)⟩,fun _ h => h,?_,?_,?_⟩
    · intro t
      change f (V (t,0)) = f (V (t,1))
      rw [show V (t,1) = V (t,0) - 1 by simp [V,he]; ring,hf.period.sub_eq]
    · intro s
      change f (V (0,s)) = _
      simp [V,hu]
    · intro s
      change f (V (1,s)) = _
      simp [V]
  rw [plus] at he
  have step : (fun t : ℝ => u (t+1)) = fun t => u t + 1 := by
    apply hf.unique (u.continuous.comp (continuous_id.add continuous_const))
      (u.continuous.add continuous_const) _ 0 (by simpa using he)
    intro t
    change f (u (t+1)) = f (u t + 1)
    rw [hf.period,hu,hu,hg.period]
  have diff : Periodic (fun t => u t - t) 1 := by
    intro t
    change u (t + 1) - (t + 1) = u t - t
    rw [show u (t+1) = u t + 1 from congrFun step t]
    ring
  have shift (t : ℝ) (k : ℤ) : u (t+k) = u t + k := by
    have h := diff.zsmul k t
    rw [zsmul_eq_mul,mul_one] at h
    linarith
  have inj : Injective u := by
    intro s t e
    obtain ⟨k,h⟩ := hg.inj s t (by rw [← hu,← hu,e])
    rw [h,shift] at e
    linarith
  refine ⟨u,?_,u.continuous,congrFun step,fun t => (hu t).symm⟩
  intro s t lt
  by_contra! h
  obtain ⟨k,hk⟩ := exists_int_gt (u s-u t)
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc (show t ≤ t+k by linarith)
    u.continuous.continuousOn (show u s ∈ Icc (u t) (u (t+k)) from
      ⟨h,by rw [shift]; linarith⟩)
  exact lt.not_ge (hv.1.trans (inj eq).le)

end Surface.Epstein
end

