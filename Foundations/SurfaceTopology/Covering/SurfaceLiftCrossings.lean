/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Intersection.CrossingFiniteness

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Curves
/-! # Signs at topological transverse lift crossings

The crossing-chart argument formerly used for hyperbolic axes is
valid for every continuous open real-valued coordinate whose zero
set projects to the reference curve.
-/
open Set Function Filter Topology
noncomputable section
namespace Surface.Covering

private theorem positive_near_zero {S : Type} [TopologicalSpace S] {x : S}
    {h : S → ℝ} (op : IsOpenMap h) (zero : h x = 0) {A : Set S} (ha : A ∈ 𝓝 x) :
    ∃ y ∈ A, 0 < h y := by
  have cl : h x ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi,zero]; exact le_rfl
  obtain ⟨_,⟨y,hy,rfl⟩,hp⟩ := mem_closure_iff_nhds.mp cl _ (op.image_mem_nhds ha)
  exact ⟨y,hy,hp⟩

private theorem positive_in_chart {S : Type} [TopologicalSpace S] {x : S}
    {h : S → ℝ} (ch : Continuous h) (op : IsOpenMap h) (zero : h x = 0)
    (e : OpenPartialHomeomorph S (ℝ × ℝ)) (src : x ∈ e.source) (center : e x = (0,0))
    (vertical : ∀ᶠ y in 𝓝 x, h y = 0 → (e y).1 = 0) {A : Set S} (ha : A ∈ 𝓝 x) :
    ∃ y ∈ A, (e y).2 = 0 ∧ 0 < h y := by
  have targ : (0,0) ∈ e.target := center ▸ e.map_source src
  have orig : e.symm (0,0) = x := by rw [← center,e.left_inv src]
  have nb := (e.continuousAt_symm targ).preimage_mem_nhds
    (show A ∩ {y | h y = 0 → (e y).1 = 0} ∈ 𝓝 (e.symm (0,0))
      from orig.symm ▸ inter_mem ha vertical)
  obtain ⟨U,u,V,v,sub⟩ := mem_nhds_prod_iff.mp (inter_mem (e.open_target.mem_nhds targ) nb)
  obtain ⟨r,rp,rv⟩ := Metric.mem_nhds_iff.mp v
  have n : U ×ˢ Metric.ball (0:ℝ) r ∈ 𝓝 (e x) := by
    rw [center]
    exact mem_nhds_prod_iff.mpr ⟨_,u,_,Metric.ball_mem_nhds _ rp,Set.Subset.rfl⟩
  obtain ⟨W,subW,ow,xw⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds src) ((e.continuousAt src).preimage_mem_nhds n))
  obtain ⟨y,yw,yp⟩ := positive_near_zero op zero (ow.mem_nhds xw)
  let T := W ∩ h ⁻¹' Ioi 0
  have ot : IsOpen T := ow.inter (isOpen_Ioi.preimage ch)
  have pop : IsOpen (Prod.fst '' (e '' T)) :=
    isOpenMap_fst _ (e.isOpen_image_of_subset_source ot (fun _ h => (subW h.1).1))
  have pm : (e y).1 ∈ Prod.fst '' (e '' T) :=
    mem_image_of_mem _ (mem_image_of_mem _ (show y ∈ T from ⟨yw,yp⟩))
  obtain ⟨z,⟨zw,zp⟩,nz⟩ : ∃ z ∈ T, (e z).1 ≠ 0 := by
    by_cases zy : (e y).1 = 0
    · have nh := pop.mem_nhds pm
      rw [zy] at nh
      obtain ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,h⟩ := positive_near_zero (Homeomorph.refl ℝ).isOpenMap (x:=(0:ℝ)) rfl nh
      exact ⟨z,hz,(show 0 < (e z).1 from h).ne'⟩
    · exact ⟨y,⟨yw,yp⟩,zy⟩
  obtain ⟨zs,zu⟩ := subW zw
  let a := (e z).1
  let f (t : ℝ) := e.symm (a,t)
  have info (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) r) :
      (a,t) ∈ e.target ∧ f t ∈ A ∧ (h (f t) = 0 → (e (f t)).1 = 0) :=
    sub (show (a,t) ∈ U ×ˢ V from ⟨zu.1,rv ht⟩)
  have cf : ContinuousOn f (Metric.ball (0:ℝ) r) := e.continuousOn_symm.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => (info t ht).1)
  have ev (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) r) : e (f t) = (a,t) :=
    e.right_inv (info t ht).1
  have base : (0:ℝ) ∈ Metric.ball (0:ℝ) r := Metric.mem_ball_self rp
  refine ⟨f 0,(info _ base).2.1,congrArg Prod.snd (ev _ base),?_⟩
  by_contra! le
  have endpos : 0 < (h ∘ f) (e z).2 := by
    change 0 < h (e.symm (e z))
    rw [e.left_inv zs]
    exact zp
  obtain ⟨t,ht,eq⟩ := (convex_ball _ _).isPreconnected.intermediate_value base zu.2
    (ch.comp_continuousOn cf) (show 0 ∈ Icc ((h ∘ f) 0) ((h ∘ f) (e z).2) from ⟨le,endpos.le⟩)
  exact nz ((congrArg Prod.fst (ev _ ht)).symm.trans ((info _ ht).2.2 eq))

private theorem positive_lift {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] {π : T → S}
    (loc : IsLocalHomeomorph π) {f : ℝ → S} (hf : Simple f) {D : Set S}
    (cross : CrossesLocally (range f) D) {u : ℝ → T} (cu : Continuous u)
    (proj : ∀ t, π (u t) = f t) {h : T → ℝ} (ch : Continuous h) (op : IsOpenMap h)
    (axis : ∀ z, h z = 0 → π z ∈ D) {t : ℝ} (hit : h (u t) = 0)
    {W : Set ℝ} (hw : W ∈ 𝓝 t) : ∃ b ∈ W, 0 < h (u b) := by
  obtain ⟨d,du,rfl⟩ := loc (u t)
  obtain ⟨e,src,center,fc,fd⟩ := cross (d (u t)) ⟨⟨t,(proj t).symm⟩,axis _ hit⟩
  obtain ⟨B,subB,ob,bt⟩ := mem_nhds_iff.mp
    (inter_mem hw (cu.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds du)))
  obtain ⟨V,ov,eq⟩ := isOpen_induced_iff.mp (hf.cover.isOpenMap B ob)
  have vt : d (u t) ∈ V := by
    rw [proj]
    change rangeFactorization f t ∈ Subtype.val ⁻¹' V
    rw [eq]
    exact mem_image_of_mem _ bt
  have v : ∀ᶠ z in 𝓝 (u t), h z = 0 → (d.trans e z).1 = 0 := by
    filter_upwards [(d.continuousAt du).eventually fd] with z hz using fun h => hz.mp (axis _ h)
  have nb : d.source ∩ d ⁻¹' (V ∩ {p | p ∈ range f ↔ (e p).2 = 0}) ∈ 𝓝 (u t) :=
    inter_mem (d.open_source.mem_nhds du)
      ((d.continuousAt du).preimage_mem_nhds (inter_mem (ov.mem_nhds vt) fc))
  obtain ⟨z,⟨zs,zv,zc⟩,hor,pos⟩ := positive_in_chart ch op hit (d.trans e) ⟨du,src⟩ center v nb
  have mem : (⟨d z,zc.mpr hor⟩ : range f) ∈ rangeFactorization f '' B := by
    rw [← eq]
    exact zv
  obtain ⟨b,hb,he⟩ := mem
  have same : u b = z := d.injOn (subB hb).2 zs ((proj b).trans (congrArg Subtype.val he))
  exact ⟨b,(subB hb).1, same.symm ▸ pos⟩


/-- A continuous open sign coordinate changes sign at a transverse
crossing of a lifted curve, purely by the crossing-chart argument. -/
theorem surface_lift_crossing_sign {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [T2Space S] {π : T → S} (loc : IsLocalHomeomorph π)
    {f : ℝ → S} (hf : Simple f) {D : Set S} (cross : CrossesLocally (range f) D)
    {u : ℝ → T} (cu : Continuous u) (proj : ∀ t, π (u t) = f t)
    {h : T → ℝ} (ch : Continuous h) (op : IsOpenMap h)
    (axis : ∀ z, h z = 0 → π z ∈ D) {t : ℝ} (hit : h (u t) = 0) :
    (∃ᶠ s in 𝓝 t, h (u s) < 0) ∧ (∃ᶠ s in 𝓝 t, 0 < h (u s)) := by
  constructor <;> apply frequently_iff.mpr <;> intro W hw
  · obtain ⟨a,ha,na⟩ := positive_lift loc hf cross cu proj ch.neg ((isOpenMap_neg ℝ).comp op)
      (fun z hz => axis z (neg_eq_zero.mp hz)) (t:=t) (by simp [hit]) hw
    exact ⟨a,ha,neg_pos.mp na⟩
  · exact positive_lift loc hf cross cu proj ch op axis hit hw

end Surface.Covering
end
