/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.InitialRepresentative

@[expose] public section

/-! # Filling a disk from a prescribed collar

If two maps have the same germs along a circle, their discrepancy on
the disk extends by the identity across its boundary. We use the inverse
of this extension as a source correction.
-/

open Set Function Filter Topology Metric
noncomputable section
namespace Teichmuller.Gardiner

private theorem maps_ball_of_identity_collar (a : OpenPartialHomeomorph ℂ ℂ)
    {z : ℂ} {s : ℝ} (hs : 0 < s) (sub : closedBall z s ⊆ a.source)
    (bd : ∀ x ∈ sphere z s, a =ᶠ[𝓝 x] id) : MapsTo a (ball z s) (ball z s) := by
  obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (x := z) |>.mpr hs.le
  have cl : x ∈ closure (ball z s) := by
    rw [closure_ball z hs.ne']
    exact sphere_subset_closedBall hx
  obtain ⟨y,ey,hy⟩ := mem_closure_iff_nhds.mp cl {w | a w = w} (bd x hx)
  change a y = y at ey
  have cont : ContinuousOn (fun w => dist (a w) z) (ball z s) :=
    (continuous_id.dist continuous_const).comp_continuousOn
      (a.continuousOn.mono (ball_subset_closedBall.trans sub))
  intro w hw
  by_contra h
  have low : dist (a y) z ≤ s := by rw [ey]; exact (mem_ball.mp hy).le
  have high : s ≤ dist (a w) z := le_of_not_gt (mt mem_ball.mpr h)
  obtain ⟨v,hv,ev⟩ := isPreconnected_ball.intermediate_value hy hw cont ⟨low,high⟩
  have bv : a v ∈ sphere z s := mem_sphere.mpr ev
  have fix : a (a v) = a v := (bd _ bv).self_of_nhds
  have eq := a.injOn (sub (sphere_subset_closedBall bv)) (sub (ball_subset_closedBall hv)) fix
  exact (mem_ball.mp hv).ne (eq ▸ mem_sphere.mp bv)

/-- Glue an open partial homeomorphism having identity boundary germs to
the identity outside a disk. The extension retains the prescribed germ
even at the points of the boundary. -/
theorem extend_identity_collar (a : OpenPartialHomeomorph ℂ ℂ)
    {z : ℂ} {s : ℝ} (hs : 0 < s) (sub : closedBall z s ⊆ a.source)
    (bd : ∀ x ∈ sphere z s, a =ᶠ[𝓝 x] id) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ x ∉ ball z s, h x = x) ∧
      ∀ x ∈ closedBall z s, h =ᶠ[𝓝 x] a := by
  classical
  let g (x : ℂ) := if x ∈ ball z s then a x else x
  have inside (x : ℂ) (hx : x ∈ ball z s) : g x = a x := ite_eq_left hx
  have off (x : ℂ) (hx : x ∉ ball z s) : g x = x := ite_eq_right hx
  have agree (x : ℂ) (hx : x ∈ closedBall z s) : g =ᶠ[𝓝 x] a := by
    rcases (mem_closedBall.mp hx).lt_or_eq with lt|eq
    · filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr lt)] with w hw
      exact inside w hw
    · filter_upwards [bd x (mem_sphere.mpr eq)] with w hw
      by_cases m : w ∈ ball z s
      · exact inside w m
      · exact (off w m).trans hw.symm
  have maps (x : ℂ) : map g (𝓝 x) = 𝓝 (g x) := by
    by_cases hx : x ∈ closedBall z s
    · rw [map_congr (agree x hx),a.map_nhds_eq (sub hx),(agree x hx).self_of_nhds]
    · have eg : g =ᶠ[𝓝 x] id := by
        filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem hx] with w hw
        exact off w (fun b => hw (ball_subset_closedBall b))
      rw [map_congr eg,eg.self_of_nhds,map_id]
      rfl
  have cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (maps x).le
  have op : IsOpenMap g := isOpenMap_iff_nhds_le.mpr fun x => (maps x).ge
  have into := maps_ball_of_identity_collar a hs sub bd
  have inj : Injective g := by
    intro x y h
    by_cases hx : x ∈ ball z s <;> by_cases hy : y ∈ ball z s
    · rw [inside x hx,inside y hy] at h
      exact a.injOn (sub (ball_subset_closedBall hx)) (sub (ball_subset_closedBall hy)) h
    · rw [inside x hx,off y hy] at h
      exact (hy (h ▸ into hx)).elim
    · rw [off x hx,inside y hy] at h
      exact (hx (h.symm ▸ into hy)).elim
    · rwa [off x hx,off y hy] at h
  have rg : range g = (ball z s)ᶜ ∪ g '' closedBall z s := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      by_cases hx : x ∈ ball z s
      · exact Or.inr ⟨x,ball_subset_closedBall hx,rfl⟩
      · exact Or.inl (by rw [off x hx]; exact hx)
    · rintro (hy|⟨x,_,rfl⟩)
      · exact ⟨y,off y hy⟩
      · exact mem_range_self x
  have cl : IsClosed (range g) := by
    rw [rg]
    exact isOpen_ball.isClosed_compl.union ((isCompact_closedBall _ _).image cont).isClosed
  have surj : Surjective g :=
    range_eq_univ.mp (IsClopen.eq_univ ⟨cl,op.isOpen_range⟩ ⟨g z,mem_range_self z⟩)
  have homeo : IsHomeomorph g := ⟨cont,op,inj,surj⟩
  exact ⟨homeo.homeomorph g,off,agree⟩

/-- Replace the map on an entire closed disk by D while retaining the
outside map. Only the matching boundary germs are used in this step. -/
theorem collar_filling (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {s : ℝ}
    (hs : 0 < s) (sub : closedBall z s ⊆ e.source) (D : ℂ ≃ₜ ℂ)
    (bd : ∀ x ∈ sphere z s, e =ᶠ[𝓝 x] D) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ x ∉ closedBall z s, f x = x) ∧
      ∀ x ∈ closedBall z s, (e ∘ f) =ᶠ[𝓝 x] D := by
  let a := e.trans D.symm.toOpenPartialHomeomorph
  have src : closedBall z s ⊆ a.source := fun _ h => ⟨sub h,trivial⟩
  have same (x : ℂ) (hx : x ∈ sphere z s) : a =ᶠ[𝓝 x] id := by
    filter_upwards [bd x hx] with w hw
    change D.symm (e w) = w
    rw [hw,D.symm_apply_apply]
  obtain ⟨h,off,act⟩ := extend_identity_collar a hs src same
  have away (x : ℂ) (hx : x ∉ closedBall z s) : h.symm x = x :=
    h.symm_apply_eq.mpr (off x (fun m => hx (ball_subset_closedBall m))).symm
  refine ⟨h.symm,away,fun x hx => ?_⟩
  have mem : h.symm x ∈ closedBall z s := by
    by_contra he
    exact he (by rw [h.symm.injective (away _ he)]; exact hx)
  filter_upwards [h.symm.continuous.continuousAt.eventually (act _ mem)] with w hw
  change h (h.symm w) = D.symm (e (h.symm w)) at hw
  rw [h.apply_symm_apply] at hw
  exact D.symm_apply_eq.mp hw.symm

/-- A positive C¹ model on a collar provides a positive C¹ replacement
on the full disk. The model itself supplies the new germs. -/
theorem smooth_collar_filling (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {s : ℝ}
    (hs : 0 < s) (sub : closedBall z s ⊆ e.source) (D : ℂ ≃ₜ ℂ)
    (pos : ∀ x, ChartPositive D x) (bd : ∀ x ∈ sphere z s, e =ᶠ[𝓝 x] D) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ x ∉ closedBall z s, f x = x) ∧
      ∀ x ∈ closedBall z s, (e ∘ f) =ᶠ[𝓝 x] D ∧ ChartPositive (e ∘ f) x := by
  obtain ⟨f,off,eq⟩ := collar_filling e hs sub D bd
  exact ⟨f,off,fun x hx => ⟨eq x hx,(pos x).congr (eq x hx)⟩⟩

/-- The previously regular set can meet every intermediate circle.
Inside the chosen collar we use the new model, and outside it the
original germs are untouched. -/
theorem disk_replacement_of_smooth_collar (e : OpenPartialHomeomorph ℂ ℂ)
    {z : ℂ} {r s : ℝ} (hr : 0 < r) (sub : closedBall z r ⊆ e.source)
    (hs : r/2 ≤ s) (sr : s ≤ r) (D : ℂ ≃ₜ ℂ)
    (pos : ∀ x, ChartPositive D x) (bd : ∀ x ∈ sphere z s, e =ᶠ[𝓝 x] D)
    {C : Set ℂ} (good : ∀ x ∈ C, ChartPositive e x) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ x ∉ closedBall z r, f x = x) ∧
      ∀ x ∈ closedBall z (r/2) ∪ C, ChartPositive (e ∘ f) x := by
  have inc : closedBall z s ⊆ closedBall z r := closedBall_subset_closedBall sr
  obtain ⟨f,off,act⟩ := smooth_collar_filling e ((half_pos hr).trans_le hs)
    (inc.trans sub) D pos bd
  refine ⟨f,fun x hx => off x (fun m => hx (inc m)),fun x hx => ?_⟩
  by_cases m : x ∈ closedBall z s
  · exact (act x m).2
  · have xc := hx.resolve_left (fun h => m (closedBall_subset_closedBall hs h))
    apply (good x xc).congr
    filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem m] with w hw
    exact congrArg e (off w hw)

end Teichmuller.Gardiner
end
