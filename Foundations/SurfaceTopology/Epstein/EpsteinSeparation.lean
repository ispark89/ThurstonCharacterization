/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinOuter

/-!
# A bicollared circle in a simply connected surface separates

Lift a circle map which winds once across the band. Its lifted middle
level separates the rims. Connectedness of the original surface and
the two half bands then gives the precise two complementary domains
and both frontiers, without a global planar model.
-/

@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S] (D : Cut S)

/-- A globally defined height with the prescribed transverse coordinate
on the reference fiber. -/
theorem height_of_simplyConnected [SimplyConnectedSpace S] :
    ∃ H : C(S,ℝ), (∀ t : I, H (D.b (1,t)) = 2*Real.pi*t.val) ∧
      H ⁻¹' {Real.pi} ⊆ D.level mid := by
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  let w : C(I,Circle) := ⟨fun s => Circle.exp (2*Real.pi*s.val),by fun_prop⟩
  obtain ⟨u,ext,band⟩ := D.glue (ContinuousMap.const _ (1:Circle)) w
    (fun _ => by simp [w]) (fun _ => by simp [w,Circle.exp_two_pi])
  have start : Circle.exp 0 = u (D.b (1,0)) := by rw [band]; simp [w]
  obtain ⟨H,⟨zero,pr⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    u (D.b (1,0)) 0 start
  have hu (x) : Circle.exp (H x) = u x := congrFun pr x
  have agree : (fun t : I => H (D.b (1,t))) = fun t : I => 2*Real.pi*t.val := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      (H.continuous.comp (D.b.continuous.comp (continuous_const.prodMk continuous_id)))
      (by fun_prop) (funext fun t => (hu _).trans (band 1 t)) 0 ?_
    simp [zero]
  refine ⟨H,congrFun agree,?_⟩
  intro x hx
  have hit : Circle.exp Real.pi = u x := (congrArg Circle.exp (show H x = Real.pi from hx)).symm.trans (hu x)
  have mem : x ∈ range D.b := by
    by_contra n
    have h : u x = 1 := ext ⟨x,Or.inl (Or.inl n)⟩
    have c := congrArg (fun z : Circle => z.val) (hit.trans h)
    simp only [Circle.coe_exp,Complex.exp_pi_mul_I,Circle.coe_one] at c
    norm_num at c
  obtain ⟨⟨z,t⟩,rfl⟩ := mem
  rw [band] at hit
  change Circle.exp Real.pi = Circle.exp (2*Real.pi*t.val) at hit
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp hit
  have e : (1:ℝ) = 2*t.val + k*2 := by apply mul_right_cancel₀ Real.pi_ne_zero; linarith
  have l : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [t.property.2])
  have r : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith [t.property.1])
  have z0 : k = 0 := by omega
  rw [z0,Int.cast_zero] at e
  exact ⟨z,congrArg D.b (Prod.ext rfl (show mid = t from Subtype.ext (show 1/2 = t.val by linarith)))⟩

theorem poles_of_simplyConnected [SimplyConnectedSpace S] :
    ¬ Joined (D.cap false) (D.cap true) := by
  intro join
  obtain ⟨H,height,core⟩ := D.height_of_simplyConnected
  let γ := (D.joined_iff.mp join).somePath
  let v := fun s => H (γ s).val
  have cv : Continuous v := H.continuous.comp (continuous_subtypeVal.comp γ.continuous)
  have l : v 0 = 0 := by
    unfold v
    rw [γ.source]
    change H (D.b (1,0)) = _
    rw [height]; simp
  have r : v 1 = 2*Real.pi := by
    unfold v
    rw [γ.target]
    change H (D.b (1,1)) = _
    rw [height]; simp
  have m : Real.pi ∈ Icc (v 0) (v 1) := by
    rw [l,r]; constructor <;> linarith [Real.pi_pos]
  obtain ⟨s,_,e⟩ := isPreconnected_univ.intermediate_value
    (mem_univ _) (mem_univ _) cv.continuousOn m
  exact (γ s).property (core e)

/-- There can be no additional component of the complement missing
the band. Such a component would be clopen in the whole surface. -/
theorem component_touches_band [ConnectedSpace S] {x : S} (hx : x ∉ D.level mid) :
    (connectedComponentIn (D.level mid)ᶜ x ∩ range D.b).Nonempty := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  let K := connectedComponentIn (D.level mid)ᶜ x
  have mx : x ∈ K := mem_connectedComponentIn hx
  by_contra no
  have sub : closure K ⊆ (D.level mid)ᶜ := by
    rintro _ m ⟨z,rfl⟩
    have inn : D.b (z,mid) ∈ interior (range D.b) :=
      surface_annulus_inner (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph
        z mid (by norm_num [mid]) (by norm_num [mid])
    obtain ⟨y,i,k⟩ := mem_closure_iff.mp m _ isOpen_interior inn
    exact no ⟨y,k,interior_subset i⟩
  have cl : IsClosed K := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure mx) sub)
  have op : IsOpen K := (D.closed_level mid).isOpen_compl.connectedComponentIn
  have eq := (show IsClopen K from ⟨cl,op⟩).eq_univ ⟨x,mx⟩
  exact no ⟨_,eq.symm.subset (mem_univ _),mem_range_self (1,mid)⟩

/-- The same two-sidedness conclusion holds on any connected surface
whenever the cap points lie in distinct components. -/
theorem two_sides_of_apart [ConnectedSpace S] (apart : ¬ Joined (D.cap false) (D.cap true)) :
    ∃ A B : Set S, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = (D.level mid)ᶜ ∧
      D.b (1,⟨1/4,by norm_num⟩) ∈ A ∧ D.b (1,⟨3/4,by norm_num⟩) ∈ B ∧
      frontier A = D.level mid ∧ frontier B = D.level mid := by
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  let W := (D.level mid)ᶜ
  have op : IsOpen W := (D.closed_level mid).isOpen_compl
  let : LocallyPathConnectedSpace W := op.locallyPathConnectedSpace
  let a := D.b (1,0)
  let b := D.b (1,1)
  have aw : a ∈ W := (D.incl (D.edge false 1)).property
  have bw : b ∈ W := (D.incl (D.edge true 1)).property
  let A := connectedComponentIn W a
  let B := connectedComponentIn W b
  have ma : a ∈ A := mem_connectedComponentIn aw
  have mb : b ∈ B := mem_connectedComponentIn bw
  have ao : IsOpen A := op.connectedComponentIn
  have bo : IsOpen B := op.connectedComponentIn
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x xa xb
    have same : B = A := (connectedComponentIn_eq xb).trans (connectedComponentIn_eq xa).symm
    have m : b ∈ connectedComponentIn W a := same.subset mb
    rw [connectedComponentIn_eq_image aw,← pathComponent_eq_connectedComponent] at m
    obtain ⟨z,joined,eq⟩ := m
    rw [show z = D.incl (D.edge true 1) from Subtype.ext eq] at joined
    exact apart (D.joined_iff.mpr joined)
  have l : (0:I) < mid := by change (0:ℝ) < 1/2; norm_num
  have r : mid < (1:I) := by change (1:ℝ)/2 < 1; norm_num
  have left (z : Circle) (t : I) (h : t < mid) : D.b (z,t) ∈ A := by
    have co := (isPreconnected_univ.prod (isPreconnected_Iio (a:=mid))).image D.b
      D.b.continuous.continuousOn
    have sub : D.b '' (univ ×ˢ Iio mid) ⊆ W := by
      rintro _ ⟨⟨y,s⟩,hs,rfl⟩ ⟨u,e⟩
      exact (show s < mid from hs.2).ne' (congrArg Prod.snd (D.inj e))
    exact co.subset_connectedComponentIn ⟨(1,0),⟨trivial,l⟩,rfl⟩ sub ⟨(z,t),⟨trivial,h⟩,rfl⟩
  have right (z : Circle) (t : I) (h : mid < t) : D.b (z,t) ∈ B := by
    have co := (isPreconnected_univ.prod (isPreconnected_Ioi (a:=mid))).image D.b
      D.b.continuous.continuousOn
    have sub : D.b '' (univ ×ˢ Ioi mid) ⊆ W := by
      rintro _ ⟨⟨y,s⟩,hs,rfl⟩ ⟨u,e⟩
      exact (show mid < s from hs.2).ne (congrArg Prod.snd (D.inj e))
    exact co.subset_connectedComponentIn ⟨(1,1),⟨trivial,r⟩,rfl⟩ sub ⟨(z,t),⟨trivial,h⟩,rfl⟩
  have cover : A ∪ B = W := by
    refine Subset.antisymm (union_subset (connectedComponentIn_subset W a)
      (connectedComponentIn_subset W b)) ?_
    intro x hx
    obtain ⟨_,m,⟨z,t⟩,rfl⟩ := D.component_touches_band hx
    have ne : t ≠ mid := fun eq => connectedComponentIn_subset W x m
      ⟨z,congrArg D.b (Prod.ext rfl eq.symm)⟩
    have mx : x ∈ connectedComponentIn W (D.b (z,t)) :=
      (connectedComponentIn_eq m).subset (mem_connectedComponentIn hx)
    rcases ne.lt_or_gt with k|k
    · exact Or.inl ((connectedComponentIn_eq (left z t k)).symm.subset mx)
    · exact Or.inr ((connectedComponentIn_eq (right z t k)).symm.subset mx)
  have front {U V : Set S} (ou : IsOpen U) (ov : IsOpen V) (d : Disjoint U V)
      (un : U ∪ V = W) (cl : D.level mid ⊆ closure U) : frontier U = D.level mid := by
    rw [frontier,ou.interior_eq]
    ext x
    constructor
    · rintro ⟨hx,n⟩
      by_contra no
      have m := (show x ∈ U ∪ V from un.symm.subset no).resolve_left n
      obtain ⟨y,yv,yu⟩ := mem_closure_iff.mp hx _ ov m
      exact disjoint_left.mp d yu yv
    · exact fun h => ⟨cl h,fun e => un.subset (Or.inl e) h⟩
  refine ⟨A,B,ao,bo,⟨⟨a,ma⟩,isPreconnected_connectedComponentIn⟩,
    ⟨⟨b,mb⟩,isPreconnected_connectedComponentIn⟩,dis,cover,
    left _ _ (by change (1:ℝ)/4 < 1/2; norm_num),
    right _ _ (by change (1:ℝ)/2 < 3/4; norm_num),
    front ao bo dis cover ?_,front bo ao dis.symm ((union_comm B A).trans cover) ?_⟩
  · rintro _ ⟨z,rfl⟩
    let f := fun t : I => D.b (z,t)
    have cf : Continuous f := D.b.continuous.comp (continuous_const.prodMk continuous_id)
    have sub : f '' Ioo 0 mid ⊆ A := by rintro _ ⟨t,ht,rfl⟩; exact left z t ht.2
    exact closure_mono sub (image_closure_subset_closure_image cf
      ⟨mid,by rw [closure_Ioo l.ne]; exact ⟨l.le,le_rfl⟩,rfl⟩)
  · rintro _ ⟨z,rfl⟩
    let f := fun t : I => D.b (z,t)
    have cf : Continuous f := D.b.continuous.comp (continuous_const.prodMk continuous_id)
    have sub : f '' Ioo mid 1 ⊆ B := by rintro _ ⟨t,ht,rfl⟩; exact right z t ht.1
    exact closure_mono sub (image_closure_subset_closure_image cf
      ⟨mid,by rw [closure_Ioo r.ne]; exact ⟨le_rfl,r.le⟩,rfl⟩)

theorem two_sides [SimplyConnectedSpace S] :
    ∃ A B : Set S, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = (D.level mid)ᶜ ∧
      D.b (1,⟨1/4,by norm_num⟩) ∈ A ∧ D.b (1,⟨3/4,by norm_num⟩) ∈ B ∧
      frontier A = D.level mid ∧ frontier B = D.level mid :=
  D.two_sides_of_apart D.poles_of_simplyConnected

end Surface.Epstein.Cut
end

open Surface.Epstein
#print axioms Cut.poles_of_simplyConnected
#print axioms Cut.two_sides_of_apart
#print axioms Cut.two_sides
