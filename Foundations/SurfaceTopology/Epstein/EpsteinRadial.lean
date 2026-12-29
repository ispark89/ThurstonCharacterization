/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPhase
@[expose] public section
open Surface.Annulus
/-! Choose two points on opposite sides of the core in one positive chart. Join them off both curves using the original return path. -/
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Epstein.Transport
open Surface.Curves
open Surface.Orientation
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
variable [SecondCountableTopology S] [OrientedSurface S]
open ModTwo

theorem positive_frame (D : Cut S) :
    ∃ (c : OpenPartialHomeomorph S ℂ) (j : Circle ≃ₜ Circle),
      j 1 = 1 ∧ c.source ⊆ range D.b ∧ test c (D.b (1,mid)) ∧
      ∀ z : Circle, ∀ t : I, 0 < t.val → t.val < 1 →
        D.b (j z,t) ∈ c.source ∧ c (D.b (j z,t)) = ((1+t.val:ℝ):ℂ)*z.val := by
  obtain ⟨a,sub,h⟩ := collar_frame D
  obtain ⟨c,e,k,r|r⟩ := orient_frame a (D.b (1,mid))
    (h (1,mid) (by norm_num [mid]) (by norm_num [mid])).1
  · refine ⟨c,Homeomorph.refl _,rfl,e ▸ sub,k,fun z t l u => ?_⟩
    obtain ⟨m,n⟩ := h (z,t) l u
    change D.b (z,t) ∈ c.source ∧ c (D.b (z,t)) = _
    rw [e,r,n,ringMap,radialBandHomeomorph_val,Complex.real_smul]
    exact ⟨m,rfl⟩
  · refine ⟨c,Homeomorph.inv _,inv_one,e ▸ sub,k,fun z t l u => ?_⟩
    obtain ⟨m,n⟩ := h (z⁻¹,t) l u
    change D.b (z⁻¹,t) ∈ c.source ∧ c (D.b (z⁻¹,t)) = _
    rw [e,r,n,ringMap,radialBandHomeomorph_val,Complex.real_smul,map_mul,
      Complex.conj_ofReal,Circle.coe_inv_eq_conj,starRingEnd_self_apply]
    exact ⟨m,rfl⟩

omit [SecondCountableTopology S] [OrientedSurface S] [T2Space S] [ChartedSpace Plane S] in
theorem along (D : Cut S) {G : Set S} (out : Disjoint (range D.b) G)
    (a b : I) (safe : ∀ t, Icc.convexComb a b t ≠ mid) :
    JoinedIn (D.level mid ∪ G)ᶜ (D.b (1,a)) (D.b (1,b)) := by
  let p : Path (D.b (1,a)) (D.b (1,b)) :=
    ⟨⟨fun t => D.b (1,Icc.convexComb a b t),D.b.continuous.comp (continuous_const.prodMk
      (Icc.continuous_convexComb a b))⟩,by simp,by simp⟩
  refine ⟨p,fun t => ?_⟩
  rintro (⟨z,h⟩|h)
  · have e : (z,mid) = (1,Icc.convexComb a b t) := D.inj h
    exact safe t (Prod.mk.inj e).2.symm
  · exact disjoint_left.mp out (mem_range_self (1,Icc.convexComb a b t)) h

omit [SecondCountableTopology S] [OrientedSurface S] [T2Space S] [ChartedSpace Plane S] in
theorem return_between (D : Cut S) {G : Set S} (out : Disjoint (range D.b) G)
    (ret : JoinedIn (D.level mid ∪ G)ᶜ (D.edge false 1).val (D.edge true 1).val)
    {a b : I} (l : a < mid) (h : mid < b) :
    JoinedIn (D.level mid ∪ G)ᶜ (D.b (1,b)) (D.b (1,a)) := by
  have x := along D out 0 a (fun t => ((Icc.convexComb_le (show (0:I) ≤ a from a.property.1) t).trans_lt l).ne)
  have y := along D out b 1 (fun t => (h.trans_le (Icc.le_convexComb (show b ≤ (1:I) from b.property.2) t)).ne')
  exact y.trans (ret.symm.trans x)

theorem samples (D : Cut S) (c : OpenPartialHomeomorph S ℂ)
    (h : D.b (1,mid) ∈ c.source) (t : test c (D.b (1,mid)))
    {r : ℝ} (rp : 0 < r) :
    ∃ a b : I, a < mid ∧ mid < b ∧
      (∀ s ∈ ({a,b} : Set I), 0 < s.val ∧ s.val < 1 ∧ test c (D.b (1,s)) ∧
        c (D.b (1,s)) ∈ ball (c (D.b (1,mid))) r) := by
  let v : I → S := fun t => D.b (1,t)
  have cv : Continuous v := D.b.continuous.comp (continuous_const.prodMk continuous_id)
  have l : (0:I) < mid := show (0:ℝ) < 1/2 by norm_num
  have u : mid < (1:I) := show (1:ℝ)/2 < 1 by norm_num
  have k : ∀ᶠ s in 𝓝 mid, 0 < s.val ∧ s.val < 1 ∧ test c (v s) ∧
      c (v s) ∈ ball (c (v mid)) r := by
    filter_upwards [Ioo_mem_nhds l u,cv.continuousAt.preimage_mem_nhds (nearby c _ h),
      cv.continuousAt.preimage_mem_nhds ((c.continuousAt h).preimage_mem_nhds (ball_mem_nhds _ rp))]
      with s a b d
    exact ⟨a.1,a.2,b.mp t,d⟩
  obtain ⟨x,y,⟨hx,hy⟩,sub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0,l⟩ ⟨1,u⟩).mp k
  obtain ⟨a,ax,am⟩ := exists_between hx
  obtain ⟨b,bm,by'⟩ := exists_between hy
  refine ⟨a,b,am,bm,?_⟩
  rintro s (rfl|m)
  · exact sub ⟨ax,am.trans hy⟩
  · rw [show s = b from m]; exact sub ⟨hx.trans bm,by'⟩
end Surface.Epstein.Transport
end
