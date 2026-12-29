/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinCountableCover
public import Foundations.SurfaceTopology.Epstein.EpsteinFilling
public import Foundations.SurfaceTopology.Epstein.EpsteinCompact
public import Foundations.SurfaceTopology.Epstein.EpsteinDescent
public import Foundations.SurfaceTopology.Epstein.EpsteinExclusion
public import Foundations.SurfaceTopology.Epstein.EpsteinPuncture
/-!
# Localizing the disk question
Only a topological embedding of the compact support of one contraction is needed.
-/
@[expose] public section
open Surface.Annulus Surface.Bigon Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {X : Type} [TopologicalSpace X]

theorem on_support {u : ℝ → X} (hu : Simple u) {x : X} (h : Move ∅ u (fun _ => x)) :
    ∃ K : Set X, IsCompact K ∧
      ((∃ j : K → OnePoint ℂ, IsEmbedding j) → BoundsDisk (range u)) := by
  obtain ⟨K,c,v,hv,e,y,n⟩ := compact_filling hu h
  refine ⟨K,c,?_⟩
  rintro ⟨j,hj⟩
  obtain ⟨k,i,b⟩ := null_in_sphere hj hv n
  refine ⟨⟨Subtype.val ∘ k,continuous_subtypeVal.comp k.continuous⟩,Subtype.val_injective.comp i,?_⟩
  change (Subtype.val ∘ k) '' _ = _
  rw [image_comp,b,← range_comp,e]

variable [T2Space X] {E : Type} [TopologicalSpace E] [T2Space E]
    [SimplyConnectedSpace E] [ChartedSpace Plane E] {p : E → X}
omit [T2Space X] [T2Space E] [SimplyConnectedSpace E] in
theorem closed_lift (cov : IsCoveringMap p) (onto : Surjective p)
    {f : ℝ → X} (hf : Simple f) {x : X} (null : Move ∅ f (fun _ => x)) :
    ∃ u : ℝ → E, Simple u ∧ InjOn p (range u) ∧ p ∘ u = f := by
  let : LocallyPathConnectedSpace E := ChartedSpace.locallyPathConnectedSpace Plane E
  obtain ⟨z,hz⟩ := onto x
  obtain ⟨u,_,proj,step⟩ := null.common_deck cov hf.cont hf.period
    (continuous_const (y:=z)) (fun _ => hz) (Homeomorph.refl E) (fun _ => rfl) (fun _ => rfl)
  have per : Periodic u 1 := fun t => (step t).symm
  have su : Simple u := ⟨u.continuous,per,fun s t e => hf.inj s t
    ((proj s).symm.trans ((congrArg p e).trans (proj t)))⟩
  have edge : InjOn p (range u) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    obtain ⟨n,hn⟩ := hf.inj s t ((proj s).symm.trans (e.trans (proj t)))
    rw [hn]; simpa using per.zsmul n t
  exact ⟨u,su,edge,funext proj⟩

theorem lifted_support (cov : IsCoveringMap p) (onto : Surjective p)
    {f : ℝ → X} (hf : Simple f) {x : X} (null : Move ∅ f (fun _ => x)) :
    ∃ K : Set E, IsCompact K ∧ ((∃ j : K → OnePoint ℂ, IsEmbedding j) → BoundsDisk (range f)) := by
  obtain ⟨u,su,edge,proj⟩ := closed_lift cov onto hf null
  obtain ⟨K,c,r⟩ := on_support su (simple_null su)
  refine ⟨K,c,fun hj => ?_⟩
  have h := descend_disk cov su edge (r hj)
  rwa [← range_comp,proj] at h

namespace Cut
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  (D : Cut S) {f g : ℝ → S}

theorem component_null (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g)) :
    let T := pathComponent (D.beta out 0)
    ∃ u : ℝ → T, Simple u ∧ (Subtype.val ∘ u = D.beta out) ∧ (∃ x, Move ∅ u (fun _ => x)) ∧
      (BoundsDisk (range u) → BoundsDisk (range (D.beta out))) := by
  intro T
  obtain ⟨F,keep,c,kill⟩ := D.component_map hg out (D.clopen_component _)
  have k (t : ℝ) : F (f t) = c := kill _ (by rw [level]; exact mem_range_self _)
  have inj : InjOn F (range g) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    have q := (keep s).symm.trans ((congrArg Subtype.val e).trans (keep t))
    have a : D.liftOff out s = D.liftOff out t :=
      D.unique_off q (fun h => disjoint_left.mp out h (mem_range_self t))
    exact congrArg Subtype.val a
  have sg : Simple (F ∘ g) := ⟨F.continuous.comp hg.cont,hg.period.comp F,
    fun s t e => hg.inj s t (inj (mem_range_self _) (mem_range_self _) e)⟩
  refine ⟨_,sg,funext keep,⟨_,collapse_homotopy hf hg free F k⟩,?_⟩
  rintro ⟨b,bi,bd⟩
  refine ⟨⟨Subtype.val ∘ b,continuous_subtypeVal.comp b.continuous⟩,Subtype.val_injective.comp bi,?_⟩
  change (Subtype.val ∘ b) '' _ = _
  rw [image_comp,bd,← range_comp]
  exact congrArg range (funext keep)

theorem planar_disk_step
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    {j : pathComponent (D.beta out 0) → OnePoint ℂ} (hj : IsEmbedding j) : BoundsDisk (range (D.beta out)) := by
  obtain ⟨u,hu,_,⟨_,n⟩,push⟩ := D.component_null hf hg free level out
  exact push (null_in_sphere hj hu n)

variable [SecondCountableTopology S] [OrientedSurface S]

theorem exact_of_disk (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g)) (disk : BoundsDisk (range (D.beta out))) :
    Exact f g := by
  obtain ⟨k,ki,kb⟩ := disk
  obtain ⟨i,hi⟩ := D.disk_hits_cap out essential ki kb
  apply D.one_cap hg level out essential ki kb hi
  intro j hj
  by_contra ne
  have both (l : Bool) : D.cap l ∈ range k := by
    rcases (show l = i ∨ l = j by cases l <;> cases i <;> cases j <;> simp_all) with e|e
    · rwa [e]
    · rwa [e]
  have join : Joined (D.cap false) (D.cap true) := by
    by_contra sep
    exact ne ((D.one_of_separated out essential sep ki kb).unique hj hi)
  apply D.not_double_cap hf hg free level out
  refine ⟨D.joined_iff.mp join,k,ki,kb,fun l => ?_⟩
  obtain ⟨z,hz⟩ := both l
  refine ⟨z,hz,lt_of_le_of_ne (by simpa only [UnitDisk,Metric.mem_closedBall,dist_zero_right]
    using z.property) ?_⟩
  intro h
  apply D.caps_off_boundary out l
  rw [← kb]; exact ⟨z,h,hz⟩

theorem annulus_support (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SimplyConnectedSpace E)
      (_ : ChartedSpace Plane E) (_ : SecondCountableTopology E)
      (p : E → pathComponent (D.beta out 0)), IsCoveringMap p ∧ Surjective p ∧
      ∃ K : Set E, IsCompact K ∧ ((∃ j : K → OnePoint ℂ, IsEmbedding j) →
        Exact f g ∧ CurveIsotopic ∅ (range f) (range g)) := by
  have := D.caps.hausdorff
  obtain ⟨u,hu,_,⟨_,n⟩,push⟩ := D.component_null hf hg free level out
  obtain ⟨E,t,s,c,a,b,p,cov,hp⟩ := D.exists_component_cover (D.beta out 0)
  obtain ⟨K,ck,r⟩ := lifted_support cov hp hu n
  refine ⟨E,t,s,c,a,b,p,cov,hp,K,ck,fun h => ?_⟩
  have ann := D.exact_of_disk hf hg free level out essential (push (r h))
  refine ⟨ann,?_⟩
  obtain ⟨W,e,l,r⟩ := ann
  have iso := surface_annulus_boundary_isotopic_general e isClosed_empty (disjoint_empty _)
  rw [l,r] at iso
  exact iso.symm
end Cut
end Surface.Epstein
end
