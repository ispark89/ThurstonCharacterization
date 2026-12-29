/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.LeafLevels
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D E : Set ℂ} {f g : ℂ → X} {A : Set X}

def IsolatedLevel (q : QuadraticDifferential P) (A : Set X) (x : X) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
    ∀ z ∈ D, f z = x → ∀ᶠ w in 𝓝 z, f w ∈ A → w.im = z.im

omit [T2Space X] in
theorem isolated_of_germ (op : IsOpen D) (nf : NaturalDevelopment q D f) {z : ℂ}
    (hz : z ∈ D) (loc : ∀ᶠ w in 𝓝 z, f w ∈ A → w.im = z.im) :
    IsolatedLevel q A (f z) := by
  intro E g oe ng u hu e
  obtain ⟨s,ss,eq⟩ := ng.match_germs nf oe op hu hz e
  let τ := fun w => z+s*(w-u)
  have ct : Continuous τ := by unfold τ; fun_prop
  have td : Tendsto τ (𝓝 u) (𝓝 z) := by simpa [τ] using (ct.continuousAt (x := u)).tendsto
  filter_upwards [eq,td.eventually loc] with w hw h m
  rw [hw] at m
  have he := h m
  rcases sq_eq_one_iff.mp ss with rfl|rfl <;> simp [τ] at he <;> linarith

omit [T2Space X] in
theorem isolated_sat (sat : HorizontalSaturated q A) :
    HorizontalSaturated q {x | IsolatedLevel q A x} := by
  intro D f op nf z w e s hz
  have kc : IsCompact (segment ℝ z w) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r,rp,sub⟩ := kc.exists_thickening_subset_open op s
  let τ := fun v : ℂ => v + (z-w)
  have ct : Continuous τ := continuous_id.add continuous_const
  have tw : Tendsto τ (𝓝 w) (𝓝 z) := by simpa [τ] using (ct.continuousAt (x := w)).tendsto
  apply isolated_of_germ op nf (s (right_mem_segment ℝ _ _))
  filter_upwards [tw.eventually (hz op nf z (s (left_mem_segment ℝ _ _)) rfl),
    Metric.ball_mem_nhds w rp] with v hv vb m
  have im : v.im = (τ v).im := by simp [τ,e]
  have h : segment ℝ v (τ v) ⊆ D := by
    apply Subset.trans _ sub
    apply (convex_segment z w).thickening r |>.segment_subset
    · exact Metric.mem_thickening_iff.mpr ⟨w,right_mem_segment ℝ _ _,vb⟩
    refine Metric.mem_thickening_iff.mpr ⟨z,left_mem_segment ℝ _ _,?_⟩
    simpa [τ,dist_eq_norm,Metric.mem_ball,show v+(z-w)-z = v-w by ring] using vb
  exact im.trans ((hv (sat op nf im h m)).trans e)

omit [T2Space X] in
theorem isolated_somewhere (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {z : ℂ} (hz : z ∈ D) (hit : f z ∈ A) (thin : Thin q A)
    (ends : closure A \ A ⊆ singularSet q) : ∃ x ∈ A, IsolatedLevel q A x := by
  obtain ⟨r,rp,b⟩ := Metric.isOpen_iff.mp op z hz
  let K := Metric.closedBall z (r/2) ∩ f ⁻¹' closure A
  have bd : Metric.closedBall z (r/2) ⊆ D :=
    (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans b
  have kc : IsClosed K := (nf.hol.continuousOn.mono bd).preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall isClosed_closure
  have part (w : K) : f w ∈ A := by
    by_contra bad
    exact nf.avoids_singularSet (bd w.property.1) (ends ⟨w.property.2,bad⟩)
  let : LocallyCompactSpace K := kc.locallyCompactSpace
  let T := levels D f A
  let : Countable T := (thin op nf).to_subtype
  let W := fun t : T => {w : K | w.val.im = t.val}
  have dense : Dense (⋃ t, interior (W t)) := by
    apply dense_iUnion_interior_of_closed
    · intro t
      exact isClosed_eq (continuous_im.comp continuous_subtypeVal) continuous_const
    exact eq_univ_of_forall fun w => mem_iUnion.mpr ⟨⟨_,w.val,⟨bd w.property.1,part w⟩,rfl⟩,rfl⟩
  have zp := Metric.mem_ball_self (x := z) (half_pos rp)
  have zk : z ∈ K := ⟨Metric.ball_subset_closedBall zp,subset_closure hit⟩
  obtain ⟨w,wb,wi⟩ := dense.inter_open_nonempty _
    (Metric.isOpen_ball.preimage (continuous_subtypeVal : Continuous ((↑) : K → ℂ)))
    ⟨⟨z,zk⟩,zp⟩
  obtain ⟨t,wt⟩ := mem_iUnion.mp wi
  obtain ⟨U,uo,eu⟩ := isOpen_induced_iff.mp (isOpen_interior (s := W t))
  have wu : w.val ∈ U := by rw [← eu] at wt; exact wt
  refine ⟨_,part w,isolated_of_germ op nf (bd w.property.1) ?_⟩
  filter_upwards [uo.mem_nhds wu,Metric.isOpen_ball.mem_nhds (show w.val ∈ Metric.ball z (r/2) from wb)] with v vu vb va
  have vk : v ∈ K := ⟨Metric.ball_subset_closedBall vb,subset_closure va⟩
  have vt : (⟨v,vk⟩ : K) ∈ interior (W t) := by rw [← eu]; exact vu
  exact (show v.im = t.val from interior_subset vt).trans (show w.val.im = t.val from interior_subset wt).symm

omit [T2Space X] in
theorem isolated_leaf [SecondCountableTopology X] {x : X} (xr : x ∉ singularSet q)
    (ends : closure (horizontalLeaf q x) \ horizontalLeaf q x ⊆ singularSet q) :
    IsolatedLevel q (horizontalLeaf q x) x := by
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development xr
  obtain ⟨y,hy,iy⟩ := isolated_somewhere vo ng v0 (by rw [g0]; exact leaf_self _ _)
    (thin_leaf xr) ends
  have m : x ∈ horizontalLeaf q y := by rw [leaf_eq hy]; exact leaf_self _ _
  intro D f op nf
  exact m _ (isolated_sat (leaf_sat x)) iy op nf
end Teichmuller.Hubbard
