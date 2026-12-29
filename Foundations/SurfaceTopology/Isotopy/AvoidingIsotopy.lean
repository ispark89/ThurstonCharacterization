/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.MarkFreeBand
public import Foundations.SurfaceTopology.Isotopy.MotionPaths

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Curves
/-! # Correcting a moving family off a finite set of labels

Local tent maps correct a small motion of a configuration while fixing
the entire compact track. The equivalence relation on time parameters
is locally constant. This also promotes a two-point ambient isotopy to
a relative isotopy for all labels on the two outer sides.
-/
open Set Function Filter Topology Metric Surface Thurston Thurston.Sphere
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Isotopy
open Pants
variable {P C D : Set Y} {p q : Y}

private theorem tent_support {ι : Type} [Fintype ι] (v : ι → ℂ) (iv : Injective v)
    {K : Set Y} (cl : IsClosed K) (off : ∀ i, (v i : Y) ∉ K) :
    ∃ R : ℝ, 0 < R ∧ (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) ∧ K ⊆ Tent.outside v R := by
  obtain ⟨r,hr,sep⟩ := Tent.radius iv
  have small : ∀ᶠ R : ℝ in 𝓝 (0:ℝ), ∀ i, closedBall (v i) R ⊆ OnePoint.some ⁻¹' Kᶜ := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a,ha,sub⟩ := nhds_basis_closedBall.mem_iff.mp
      ((cl.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds (off i))
    filter_upwards [gt_mem_nhds ha] with b hb using (closedBall_subset_closedBall hb.le).trans sub
  have pos : ∀ᶠ R : ℝ in 𝓝[>] (0:ℝ), 0 < R := self_mem_nhdsWithin
  obtain ⟨R,hR,lt,u⟩ := (pos.and (((eventually_lt_nhds hr).and small).filter_mono
    nhdsWithin_le_nhds)).exists
  refine ⟨R,hR,fun i j ne => lt.le.trans (sep i j ne),?_⟩
  rintro _ hz ⟨w,hw,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  exact u i hi hz

/-- A small piece of a path can be corrected relative to the finite
labels without changing the image of the moving compact set. -/
private theorem correct_near {K : Set Y} (fin : P.Finite) (cl : IsClosed K)
    (dis : Disjoint P K) (a : I → Y ≃ₜ Y)
    (ca : Continuous fun z : I × Y => a z.1 z.2) (s : I) (start : a s = Homeomorph.refl Y)
    (sub : ∀ t, a t '' C ⊆ K) : ∀ᶠ t in 𝓝 s, CurveIsotopic P C (a t '' C) := by
  classical
  let := fin.fintype
  obtain ⟨p,_,hp⟩ := (Set.infinite_univ (α := Y)).exists_notMem_finite fin
  obtain ⟨j,_,jp⟩ := send_to_infty p
  have pole (x : P) : j x.val ∈ south.source := by
    rw [south_source]
    exact fun e => hp (j.injective ((show j x.val = ∞ from e).trans jp.symm) ▸ x.property)
  let v (i : P) := south (j i.val)
  have vc (i : P) : (v i : Y) = j i.val := south.left_inv (pole i)
  have iv : Injective v := fun i k e => Subtype.ext (j.injective
    ((vc i).symm.trans ((congrArg OnePoint.some e).trans (vc k))))
  have clear (i : P) : (v i : Y) ∉ j '' K := by
    rw [vc,j.injective.mem_set_image]
    exact disjoint_left.mp dis i.property
  obtain ⟨R,pos,sep,away⟩ := tent_support v iv (j.isClosedMap _ cl) clear
  let f (t : I) (i : P) := j (a t i.val)
  have cs (i : P) : Continuous (fun t => f t i) :=
    j.continuous.comp (ca.comp (continuous_id.prodMk continuous_const))
  have first (i : P) : f s i = j i.val := by simp [f,start]
  have fs (i : P) : f s i ∈ south.source := first i ▸ pole i
  let d (t : I) (i : P) := south (f t i) - v i
  have ds : d s = 0 := by funext i; simp [d,first,v]
  have cd : ContinuousAt d s := continuousAt_pi.mpr fun i =>
    ((south.continuousAt (fs i)).comp (f := fun t => f t i) (cs i).continuousAt).sub continuousAt_const
  have small : ∀ᶠ t in 𝓝 s, Tent.size (d t) < R ∧ ∀ i, f t i ∈ south.source := by
    refine ( (Tent.cont_size.continuousAt.comp cd).eventually
      (gt_mem_nhds (show Tent.size (d s) < R by simp [ds,Tent.size,pos])) ).and ?_
    exact eventually_all.mpr fun i => (cs i).continuousAt.eventually
      (south.open_source.eventually_mem (fs i))
  obtain ⟨U,hU,op,us⟩ := _root_.mem_nhds_iff.mp small
  let : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  filter_upwards [(op.pathComponentIn s).mem_nhds (mem_pathComponentIn_self us)] with t ht
  change JoinedIn U s t at ht
  let γ := ht.somePath
  have good (r : I) : Tent.size (d (γ r)) < R ∧ ∀ i, f (γ r) i ∈ south.source :=
    hU (ht.somePath_mem r)
  have path : Continuous (d ∘ γ) := continuous_pi fun i =>
    (south.continuousOn.comp_continuous ((cs i).comp γ.continuous)
      (fun r => (good r).2 i)).sub continuous_const
  let b (r : I) := (j.trans (Tent.maps v R (d (γ r)))).trans j.symm
  have cb : Continuous (fun z : I × Y => b z.1 z.2) :=
    j.symm.continuous.comp ((Tent.joint v path (fun r => (good r).1)).comp
      (continuous_fst.prodMk (j.continuous.comp continuous_snd)))
  have bs : b 0 = a (γ 0) := by
    ext x
    simp [b,γ,ds,Tent.zero,start]
  have agree (r : I) (x : Y) (hx : x ∈ P) : b r x = a (γ r) x := by
    apply j.symm_apply_eq.mpr
    let i : P := ⟨x,hx⟩
    change Tent.maps v R (d (γ r)) (j i.val) = f (γ r) i
    rw [← vc i,Tent.place sep (good r).1 i]
    simp only [d,add_sub_cancel]
    exact south.left_inv ((good r).2 i)
  have rel := Tent.relative_path (a := b) (b := a ∘ γ) bs cb
    (ca.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)) agree
  have iso := CurveIsotopic.change_marking rel (Q := b 1 '' P) (by
    exact (rel.image_marking (Q := a (γ 1) '' P) rfl).symm) C
  have back := iso.image (b 1).symm (Q := P) (by rw [Homeomorph.image_symm,preimage_image_eq _ (b 1).injective])
  rw [Homeomorph.image_symm,preimage_image_eq _ (b 1).injective] at back
  have fix (x) (hx : x ∈ K) : (b 1).symm x = x := by
    apply (b 1).symm_apply_eq.mpr
    simp only [b,Homeomorph.trans_apply,Tent.fixed (away (mem_image_of_mem j hx)),
      Homeomorph.symm_apply_apply]
  rw [← Homeomorph.image_symm] at back
  change CurveIsotopic P C ((b 1).symm '' (a (γ 1) '' C)) at back
  have eq : (b 1).symm '' (a t '' C) = a t '' C :=
    (Set.image_congr (show EqOn (b 1).symm id (a t '' C) from
      fun x hx => fix x (sub _ hx))).trans (Set.image_id _)
  rwa [show γ 1 = t from γ.target,eq] at back

/-- A path of homeomorphisms keeping the moving curve off the finite
marked set yields an ambient isotopy rel marks. -/
theorem isotopic_of_avoiding_track (fin : P.Finite) (cc : IsCompact C)
    (a : I → Y ≃ₜ Y) (ca : Continuous fun z : I × Y => a z.1 z.2)
    (av : ∀ t, ∀ x ∈ C, a t x ∉ P) :
    CurveIsotopic P (a 0 '' C) (a 1 '' C) := by
  let K := (fun z : I × Y => a z.1 z.2) '' (univ ×ˢ C)
  have cl : IsClosed K := ((isCompact_univ.prod cc).image ca).isClosed
  have dis : Disjoint P K := by
    apply disjoint_right.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact av z.1 _ hz.2
  refine isPreconnected_univ.induction₂
    (fun s t : I => CurveIsotopic P (a s '' C) (a t '' C)) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
    (mem_univ 0) (mem_univ 1)
  intro s _
  let b (t : I) := (a s).symm.trans (a t)
  have eq (t : I) : b t '' (a s '' C) = a t '' C := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => by simp [b]
  have sub (t) : b t '' (a s '' C) ⊆ K := by
    rw [eq]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(t,x),⟨trivial,hx⟩,rfl⟩
  have cb : Continuous fun z : I × Y => b z.1 z.2 :=
    ca.comp (continuous_fst.prodMk ((a s).symm.continuous.comp continuous_snd))
  have h := correct_near fin cl dis b cb s (by ext; simp [b]) sub
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  rwa [eq] at ht

/-- A two-point isotopy suffices if two disjoint connected open
regions missed by both endpoint curves carry all labels. -/
theorem promote_in_regions {U V : Set Y} (fin : P.Finite) (ec : EssentialCurve P C)
    (op : IsOpen U) (co : IsPreconnected U) (op' : IsOpen V) (co' : IsPreconnected V)
    (apart : Disjoint U V) (cover : P ⊆ U ∪ V) (excluded : C ∪ D ⊆ (U ∪ V)ᶜ)
    (lp : p ∈ P) (rp : q ∈ P) (pu : p ∈ U) (qv : q ∈ V)
    (iso : CurveIsotopic {p,q} C D) : CurveIsotopic P C D := by
  obtain ⟨u,⟨H,hH⟩,im⟩ := iso
  let a (t : I) := (hH t).homeomorph (fun x : Y => H (t,x))
  have ca : Continuous (fun z : I × Y => a z.1 z.2) := H.continuous
  let f := walk ec.1.some.symm
  have hf : Simple f := walk_simple _
  have r : range f = C := walk_range _
  let G : C(I × I,Y) := ⟨fun z => a z.1 (f z.2),
    ca.comp (continuous_fst.prodMk (hf.cont.comp (continuous_subtypeVal.comp continuous_snd)))⟩
  have miss (z : I × I) (w : Y) (hw : w ∈ ({p,q} : Set Y)) (wp : w ∈ P) : G z ≠ w := by
    have fixed : a z.1 w = w := H.eq_fst z.1 hw
    intro e
    have eq : f (z.2 : ℝ) = w := (a z.1).injective (e.trans fixed.symm)
    exact away ec wp (r ▸ (show w ∈ range f from ⟨_,eq⟩))
  obtain ⟨b,fix,clear⟩ := avoid_marks op co op' co' apart fin cover pu qv
    G (fun z => ⟨miss z p (by simp) lp,miss z q (by simp) rp⟩)
  have avoid (t : I) (x) (hx : x ∈ C) : b (a t x) ∉ P := by
    obtain ⟨v,rfl⟩ := r.symm.subset hx
    obtain ⟨s,hs⟩ := covers_I hf.period v
    rw [← hs]; exact clear (t,s)
  have cc := (closed_of_circle ec.1).isCompact
  have rel := isotopic_of_avoiding_track fin cc (fun t => (a t).trans b) (b.continuous.comp ca) avoid
  have cf : b '' C = C := (image_congr (show EqOn b id C from
    fun x hx => fix _ (excluded (Or.inl hx)))).trans (image_id _)
  have df : b '' D = D := (image_congr (show EqOn b id D from
    fun x hx => fix _ (excluded (Or.inr hx)))).trans (image_id _)
  have az : a 0 = Homeomorph.refl Y := by ext x; exact H.apply_zero x
  have ao : a 1 = u := by ext x; exact H.apply_one x
  change CurveIsotopic P ((b ∘ a 0) '' C) ((b ∘ a 1) '' C) at rel
  rw [Set.image_comp,Set.image_comp,az,ao,im,df] at rel
  change CurveIsotopic P (b '' (id '' C)) D at rel
  rwa [image_id,cf] at rel

/-- For disjoint curves with every label on one of the two outer
sides, a two-mark isotopy can be corrected to fix all the labels. -/
theorem _root_.Surface.Annulus.OuterSides.promote (h : OuterSides P C D p q)
    (fin : P.Finite) (ec : EssentialCurve P C) (ed : EssentialCurve P D)
    (iso : CurveIsotopic {p,q} C D) : CurveIsotopic P C D := by
  exact promote_in_regions fin ec (open_side ec p) isPreconnected_connectedComponentIn
    (open_side ed q) isPreconnected_connectedComponentIn h.apart h.cover
    (h.region ec.1 ed.1).2.2.1 h.left h.right (mem_connectedComponentIn (away ec h.left))
    (mem_connectedComponentIn (away ed h.right)) iso

end Surface.Isotopy
end
