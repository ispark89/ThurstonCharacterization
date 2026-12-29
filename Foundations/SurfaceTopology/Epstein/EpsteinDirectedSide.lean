/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinOrientSign
public import Foundations.SurfaceTopology.Epstein.EpsteinCompactJordan

@[expose] public section
open HyperbolicSurface.Representatives
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

open Surface.Orientation

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
  [SecondCountableTopology X] [OrientedSurface X]
  {f : ℝ → X} {U A B : Set X} {x : X} {c : OpenPartialHomeomorph X ℂ}

private def bit (A : Set X) := A.indicator (fun _ => (1 : ZMod 2))

/-- An oriented parametrization labels the interior on the same side
along the entire Jordan curve. -/
private theorem directed_bit (hf : Simple f) (s : Split (range f) A B) :
    ∃ i, ∀ (x : X), x ∈ range f → ∀ (c : OpenPartialHomeomorph X ℂ) (U : Set X),
      x ∈ U → Directed f c U →
        ∀ᶠ y in 𝓝 x, y ∉ range f → bit A y - bit (upper c U) y = i := by
  have a : GoodSide (range f) univ A B :=
    ⟨isOpen_univ,s.oa,s.ob,s.dis,by rw [s.cover,compl_eq_univ_sdiff],
      fun _ h => s.fa.symm.subset h.1,fun _ h => s.fb.symm.subset h.1⟩
  choose d V m h using (fun x : range f => directed_at hf x.property)
  have labels (x : range f) : Label (range f) (V x) (bit (upper (d x) (V x))) :=
    (goodside_of_chart (d x) (h x).op (h x).src (h x).axis).label
  choose i hi using (fun x : range f => a.label.diff (labels x) (Jordan.sides hf.circle)
    univ_mem ((h x).op.mem_nhds (m x)))
  have compat (z : range f) (c : OpenPartialHomeomorph X ℂ) (U : Set X)
      (zc : z.val ∈ U) (p : Directed f c U) :
      ∀ᶠ y in 𝓝 z.val, y ∉ range f → bit A y - bit (upper c U) y = i z := by
    filter_upwards [agree_upper hf p (h z) z.property zc (m z),hi z] with y e l
    have eq : bit (upper c U) y = bit (upper (d z) (V z)) y := by
      by_cases b : y ∈ upper c U
      · simp [bit,b,e.mp b]
      · simp [bit,b,mt e.mpr b]
    rw [eq]
    exact l
  let : ConnectedSpace (range f) := isConnected_iff_connectedSpace.mp (Jordan.con hf.circle)
  have loc (z : range f) : ∀ᶠ w in 𝓝 z, i z = i w := by
    have t := (hi z).eventually_nhds.and (show ∀ᶠ x in 𝓝 z.val, x ∈ V z from
      (h z).op.mem_nhds (m z))
    filter_upwards [continuous_subtypeVal.continuousAt.eventually t] with w l
    obtain ⟨y,⟨e,k⟩,n,_⟩ := a.label.changes _ (mem_univ w.val) w.property _
      (l.1.and (compat w (d z) (V z) l.2 (h z))) 0
    exact (e n).symm.trans (k n)
  let z : range f := ⟨f 0,mem_range_self _⟩
  refine ⟨i z,fun x hx c U m' p => ?_⟩
  have eq := isPreconnected_univ.induction₂ (fun u v => i u = i v)
    (fun w _ => (loc w).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (mem_univ z) (mem_univ ⟨x,hx⟩)
  rw [eq]
  exact compat _ c U m' p

omit [OrientedSurface X] [SecondCountableTopology X] in
private theorem directed_pull (hf : Simple f) (R : X ≃ₜ X)
    (pos : ∀ y, test c (R y) → test (c ∘ R) y)
    {s t : ℝ} (near : ∀ᶠ v in 𝓝 s, R (f v) = f (v-s+t))
    (m : R (f s) ∈ U) (p : Directed f c U) :
    ∃ W : Set X, f s ∈ W ∧ Directed f (R.toOpenPartialHomeomorph.trans c) W ∧
      W ⊆ R ⁻¹' U := by
  have base : R (f s) = f t := by simpa using near.self_of_nhds
  obtain ⟨J,o,l,e⟩ := p.inc
  obtain ⟨w,hw,eq⟩ := e ⟨⟨t,base.symm⟩,m⟩
  obtain ⟨n,hn⟩ := hf.inj w t (eq.trans base)
  have ev : ∀ᶠ v in 𝓝 s, R (f v) = f (v-s+w) ∧ v-s+w ∈ J := by
    have cv : Continuous (fun v : ℝ => v-s+w) := by fun_prop
    filter_upwards [near,cv.continuousAt.preimage_mem_nhds (o.mem_nhds (by simpa using hw))]
      with v a b
    refine ⟨a.trans ?_,b⟩
    rw [hn,← add_assoc]
    simpa using (hf.period.zsmul n (v-s+t)).symm
  obtain ⟨K,k,ok,hk⟩ := mem_nhds_iff.mp ev
  obtain ⟨V,ov,v⟩ := walk_open hf ok
  let T := Homeomorph.addRight (w-s)
  obtain ⟨Y,oy,y⟩ := walk_open hf (T.isOpenMap _ ok)
  have yup : R (f s) ∈ Y := (y _ ⟨w,eq⟩).mpr
    ⟨w,⟨s,hk,show s+(w-s)=w by ring⟩,eq⟩
  let W := V ∩ R ⁻¹' (U ∩ Y)
  have wv (z) (h : z ∈ W) : R z ∈ U := h.2.1
  refine ⟨W,⟨(v _ (mem_range_self _)).mpr ⟨s,hk,rfl⟩,m,yup⟩,
    ⟨ov.inter ((p.op.inter oy).preimage R.continuous),
      fun z h => ⟨trivial,p.src (wv z h)⟩,fun z h => pos z (p.pos _ (wv z h)),?_,
      K,ok,?_,fun z h => (v z h.1).mp h.2.1⟩,fun z h => wv z h⟩
  · intro z h
    change z ∈ range f ↔ (c (R z)).im = 0
    rw [← p.axis _ (wv z h)]
    constructor
    · intro r
      obtain ⟨a,b,rfl⟩ := (v _ r).mp h.1
      exact ⟨_,(k b).1.symm⟩
    · intro r
      obtain ⟨_,⟨a,b,rfl⟩,u⟩ := (y _ r).mp h.2.2
      exact ⟨a,R.injective ((k b).1.trans ((congrArg f
        (show a-s+w = a+(w-s) by ring)).trans u))⟩
  · intro a ha b hb ab
    change (c (R (f a))).re < (c (R (f b))).re
    rw [(k ha).1,(k hb).1]
    exact l (k ha).2 (k hb).2 (by linarith)


theorem directed_interior (hf : Simple f) (split : Split (range f) A B) (R : X ≃ₜ X)
    (pos : ∀ (c : OpenPartialHomeomorph X ℂ) y, test c (R y) → test (c ∘ R) y)
    {s t : ℝ} (near : ∀ᶠ v in 𝓝 s, R (f v) = f (v-s+t)) :
    ∃ z ∈ A, R z ∈ A := by
  have base : R (f s) = f t := by simpa using near.self_of_nhds
  have h : R (f s) ∈ range f := ⟨_,base.symm⟩
  obtain ⟨c,U,m,p⟩ := directed_at hf h
  obtain ⟨V,v,q,sub⟩ := directed_pull hf R (pos c) near m p
  obtain ⟨i,hi⟩ := directed_bit hf split
  have rx := R.continuous.continuousAt (x := f s) |>.eventually (hi _ h c U m p)
  obtain ⟨W,w,o,b⟩ := mem_nhds_iff.mp
    (((hi _ (mem_range_self s) _ V v q).and rx).and (q.op.mem_nhds v))
  obtain ⟨z,k,l⟩ := touches (frontier_subset_closure
    (split.fa.symm.subset (mem_range_self s))) o b
  obtain ⟨⟨e,g⟩,a⟩ := w k
  have nz := split.off l
  have nr : R z ∉ range f := fun r => nz ((q.axis _ a).mpr ((p.axis _ (sub a)).mp r))
  have dif := (e nz).trans (g nr).symm
  have eq : bit (upper (R.toOpenPartialHomeomorph.trans c) V) z = bit (upper c U) (R z) := by
    have h1 : z ∈ upper (R.toOpenPartialHomeomorph.trans c) V ↔ R z ∈ upper c U :=
      ⟨fun u => ⟨sub a,u.2⟩,fun u => ⟨a,u.2⟩⟩
    by_cases m' : R z ∈ upper c U
    · simp [bit,m',h1.mpr m']
    · simp [bit,m',mt h1.mp m']
  rw [eq] at dif
  refine ⟨z,l,?_⟩
  by_contra n
  have eq' : bit A z = bit A (R z) := sub_left_inj.mp dif
  simp [bit,l,n] at eq'

/-- Use the standard real frame on the complex plane. -/
local instance planarAtlas : ChartedSpace Plane ℂ :=
  frame.toHomeomorph.isOpenEmbedding.singletonChartedSpace

local instance planarOrientation : OrientedSurface ℂ := by
  constructor
  intro c hc d hd
  have e : c = d := (show c = _ from Set.mem_singleton_iff.mp hc).trans
    (Set.mem_singleton_iff.mp hd).symm
  rw [← e]
  apply (orientation_iff _).mpr
  intro p hp
  refine ⟨fun _ => 0,?_⟩
  filter_upwards [nhdsWithin_le_nhds (c.open_target.mem_nhds hp.1)] with y hy
  exact ⟨continuousAt_const,by
    change toC (c (c.symm y)) - toC (c (c.symm p)) = _
    rw [c.right_inv hy,c.right_inv hp.1,Complex.exp_zero,mul_one]⟩

theorem positive_interior {j : ℝ → ℂ} (hj : Simple j) {A B : Set ℂ}
    (split : Split (range j) A B) (R : ℂ ≃ₜ ℂ) (pos : ∀ y, SameOrientation y id R)
    {s t : ℝ} (near : ∀ᶠ v in 𝓝 s, R (j v) = j (v-s+t)) :
    ∃ z ∈ A, R z ∈ A := by
  have eq (x : ℂ) : (toC ∘ chartAt Plane x) = id :=
    funext fun y => frame.symm_apply_apply y
  apply directed_interior hj split R _ near
  intro c y h
  unfold test at *
  rw [eq] at h ⊢
  exact (pos y).trans (h.chart R.toOpenPartialHomeomorph trivial rfl)

end Surface.Epstein
end

