/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.DiskNeighborhood
public import Foundations.SurfaceTopology.Annulus.AnnulusConstruction
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

@[expose] public section
open Surface.Annulus Surface.Curves
/-! # Two-dimensional invariance of domain

Localize the axiom-free sphere-annulus frontier theorem in coordinate
charts. A small annulus with the chosen point on an interior level
fits inside any coordinate neighborhood. -/
open Set Function Topology Surface Thurston Metric Filter
open scoped unitInterval OnePoint
noncomputable section
namespace Surface.Disk

/-- An embedded compact annulus lying in one coordinate chart is
ambiently open at every interior level. -/
theorem chart_annulus_inner {S : Type} [TopologicalSpace S] [T2Space S]
    (e : OpenPartialHomeomorph S ℂ) (f : Circle × I → S)
    (cf : Continuous f) (inj : Injective f) (sub : range f ⊆ e.source)
    (z : Circle × I) (h0 : z.2 ≠ 0) (h1 : z.2 ≠ 1) :
    f z ∈ interior (range f) := by
  let F : Circle × I → OnePoint ℂ := fun w => (e (f w) : OnePoint ℂ)
  have cF : Continuous F := OnePoint.continuous_coe.comp
    (e.continuousOn.comp_continuous cf (fun w => sub (mem_range_self w)))
  have iF : Injective F := fun x y h =>
    inj (e.injOn (sub (mem_range_self x)) (sub (mem_range_self y)) (OnePoint.coe_injective h))
  let E : Circle × I ≃ₜ range F := (cF.isClosedEmbedding iF).isEmbedding.toHomeomorph
  have eq : E.symm (E z) = z := E.symm_apply_apply _
  have inF : F z ∈ interior (range F) := by
    by_contra bad
    have bd : (E z).val ∈ frontier (range F) :=
      ⟨subset_closure (E z).property,bad⟩
    have h := sphere_annulus_frontier (Homeomorph.refl _) E (E z) bd
    rw [eq] at h
    exact h.elim h0 h1
  let U : Set S := e.source ∩ e ⁻¹' (OnePoint.some ⁻¹' interior (range F))
  have uo : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_interior.preimage OnePoint.continuous_coe)
  have uz : f z ∈ U := ⟨sub (mem_range_self _), inF⟩
  have us : U ⊆ range f := by
    rintro x ⟨xs,hx⟩
    obtain ⟨w,hw⟩ := interior_subset hx
    exact ⟨w,e.injOn (sub (mem_range_self w)) xs (OnePoint.coe_injective hw)⟩
  exact interior_mono us (uo.interior_eq.symm ▸ uz)

/-- A continuous injective map on an open subset of the plane into a
Hausdorff surface has open image (invariance of domain in dimension two).
Only the ordinary topological chart structure of the target is used. -/
theorem plane_surface_open {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {U : Set ℂ} (uo : IsOpen U) {f : ℂ → S}
    (cf : ContinuousOn f U) (inj : InjOn f U) : IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,pu,rfl⟩
  let e := (chartAt Plane (f p)).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have es : f p ∈ e.source := mem_chart_source Plane (f p)
  have nb : U ∩ f ⁻¹' e.source ∈ 𝓝 p := by
    have h := ((cf p pu).continuousAt (uo.mem_nhds pu)).preimage_mem_nhds (e.open_source.mem_nhds es)
    exact inter_mem (uo.mem_nhds pu) h
  obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp nb
  let d := r/4
  have dp : 0 < d := by dsimp [d]; positivity
  let k (z : Circle × I) : ℂ := p + d • ((1+z.2.val) • (z.1 : ℂ) - (3/2:ℂ))
  have ck : Continuous k := by unfold k; fun_prop
  have ksub (z : Circle × I) : k z ∈ ball p r := by
    rw [mem_ball,dist_eq_norm]
    change ‖p + d • ((1+z.2.val) • (z.1 : ℂ) - (3/2:ℂ)) - p‖ < r
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg dp.le]
    have ha := norm_sub_le ((1+z.2.val) • (z.1:ℂ)) (3/2:ℂ)
    rw [norm_smul,Real.norm_of_nonneg (by linarith [z.2.property.1] : 0 ≤ 1+z.2.val),Circle.norm_coe,mul_one] at ha
    have hconst : ‖(3/2:ℂ)‖ = (3/2:ℝ) := by norm_num [norm_div]
    rw [hconst] at ha
    have hd : d * ‖(1+z.2.val) • (z.1:ℂ) - 3/2‖ ≤ d * (1+z.2.val+3/2) :=
      mul_le_mul_of_nonneg_left ha dp.le
    have ht : d * (1+z.2.val+3/2) ≤ d*(7/2) :=
      mul_le_mul_of_nonneg_left (by linarith [z.2.property.2]) dp.le
    exact (hd.trans ht).trans_lt (by dsimp [d]; linarith)
  have ki : Injective k := by
    rintro ⟨z,t⟩ ⟨w,s⟩ h
    change p + d • ((1+t.val) • (z:ℂ) - (3/2:ℂ)) =
      p + d • ((1+s.val) • (w:ℂ) - (3/2:ℂ)) at h
    have hh := smul_right_injective ℂ dp.ne' (add_left_cancel h)
    have e' : (1+t.val) • (z:ℂ) = (1+s.val) • (w:ℂ) := by
      linear_combination hh
    have hn := congrArg norm e'
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith [t.property.1] : 0 ≤ 1+t.val),
      Real.norm_of_nonneg (by linarith [s.property.1] : 0 ≤ 1+s.val),Circle.norm_coe,Circle.norm_coe,mul_one,mul_one] at hn
    have ts : t = s := Subtype.ext (by linarith)
    subst s
    have pos : 0 < 1+t.val := by linarith [t.property.1]
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ pos.ne' e')) rfl
  let m : I := ⟨1/2,by norm_num,by norm_num⟩
  let z : Circle × I := (1,m)
  have kp : k z = p := by
    change p + d • ((1+(1/2:ℝ)) • ((1:Circle):ℂ) - (3/2:ℂ)) = p
    rw [Circle.coe_one,Complex.real_smul]
    norm_num
  let F := f ∘ k
  have ku (w : Circle × I) : k w ∈ U := (rs (ksub w)).1
  have cF : Continuous F := cf.comp_continuous ck ku
  have iF : Injective F := fun a b h => ki (inj (ku a) (ku b) h)
  have Fsub : range F ⊆ e.source := by rintro _ ⟨w,rfl⟩; exact (rs (ksub w)).2
  have hz0 : z.2 ≠ 0 := fun h => by have eq := congrArg Subtype.val h; norm_num [z,m] at eq
  have hz1 : z.2 ≠ 1 := fun h => by have eq := congrArg Subtype.val h; norm_num [z,m] at eq
  have h := chart_annulus_inner e F cF iF Fsub z hz0 hz1
  have Fs : range F ⊆ f '' U := by rintro _ ⟨w,rfl⟩; exact ⟨k w,ku w,rfl⟩
  apply mem_of_superset (isOpen_interior.mem_nhds (show f p ∈ interior (range F) from by
    change f (k z) ∈ _ at h
    rwa [kp] at h))
  exact interior_subset.trans Fs


/-- Invariance of domain for arbitrary Hausdorff topological surfaces
(without boundary), localized in the chart of the domain. -/
theorem surface_invariance_of_domain {S T : Type} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace T] [T2Space T] [ChartedSpace Plane S] [ChartedSpace Plane T]
    {U : Set S} (uo : IsOpen U) {f : S → T} (cf : ContinuousOn f U)
    (inj : InjOn f U) : IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,pu,rfl⟩
  let e := (chartAt Plane p).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have ps : p ∈ e.source := mem_chart_source Plane p
  let V := e '' (U ∩ e.source)
  have vo : IsOpen V := e.isOpen_image_of_subset_source (uo.inter e.open_source) inter_subset_right
  have vs : V ⊆ e.target := by rintro _ ⟨y,hy,rfl⟩; exact e.map_source hy.2
  have back (z : ℂ) (hz : z ∈ V) : e.symm z ∈ U := by
    obtain ⟨w,hw,rfl⟩ := hz
    rw [e.left_inv hw.2]; exact hw.1
  have cg : ContinuousOn (f ∘ e.symm) V :=
    cf.comp (e.continuousOn_symm.mono vs) back
  have ig : InjOn (f ∘ e.symm) V := fun _ hx _ hy eq =>
    e.symm.injOn (vs hx) (vs hy) (inj (back _ hx) (back _ hy) eq)
  have op := plane_surface_open vo cg ig
  have mem : f p ∈ (f ∘ e.symm) '' V :=
    ⟨e p,⟨p,⟨pu,ps⟩,rfl⟩,congrArg f (e.left_inv ps)⟩
  exact mem_of_superset (op.mem_nhds mem) (by rintro _ ⟨z,hz,rfl⟩; exact ⟨_,back z hz,rfl⟩)

/-- A continuous homeomorphism onto an embedded closed disk already
identifies its parameter interior with the ambient interior. -/
def DiskRegion.of_homeomorph {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {B : Set S} (e : UnitDisk ≃ₜ B) : DiskRegion B := by
  classical
  let f : ℂ → S := fun z => if hz : z ∈ UnitDisk then (e ⟨z,hz⟩).val else (e ⟨0,mem_closedBall_self zero_le_one⟩).val
  have fe (z : UnitDisk) : f z.val = (e z).val := by dsimp [f]; rw [dite_eq_left z.property]
  have sub : ball (0:ℂ) 1 ⊆ UnitDisk := ball_subset_closedBall
  have cf : ContinuousOn f (ball (0:ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : ball (0:ℂ) 1 → UnitDisk := fun z => ⟨z.val,sub z.property⟩
    exact (continuous_subtypeVal.comp (e.continuous.comp (continuous_subtypeVal.subtype_mk _))).congr
      (fun z => (fe (k z)).symm)
  have fi : InjOn f (ball (0:ℂ) 1) := by
    intro z hz w hw eq
    simpa only using congrArg Subtype.val (e.injective (Subtype.ext
      ((fe ⟨z,sub hz⟩).symm.trans (eq.trans (fe ⟨w,sub hw⟩)))))
  have op := plane_surface_open isOpen_ball cf fi
  have fs : f '' ball (0:ℂ) 1 ⊆ B := by
    rintro _ ⟨z,hz,rfl⟩
    rw [fe (⟨z,sub hz⟩ : UnitDisk)]
    exact (e _).property
  refine ⟨e,fun z => ⟨?_,?_⟩⟩
  · intro zi
    let g : S → ℂ := fun w => if hw : w ∈ B then (e.symm ⟨w,hw⟩).val else 0
    have ge (w : B) : g w.val = (e.symm w).val := by simp [g,w.property]
    let k : interior B → B := fun w => ⟨w.val,interior_subset w.property⟩
    have cg : ContinuousOn g (interior B) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).congr
        (fun w => (ge (k w)).symm)
    have gi : InjOn g (interior B) := by
      intro a ha b hb eq
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext
        ((ge ⟨a,interior_subset ha⟩).symm.trans (eq.trans (ge ⟨b,interior_subset hb⟩)))))
    let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
    have go := surface_invariance_of_domain isOpen_interior cg gi
    have gz : g (e z).val = z.val := (ge (e z)).trans (congrArg Subtype.val (e.symm_apply_apply z))
    have mem : z.val ∈ g '' interior B := ⟨_,zi,gz⟩
    have gs : g '' interior B ⊆ UnitDisk := by
      rintro _ ⟨w,hw,rfl⟩
      rw [ge (⟨w,interior_subset hw⟩ : B)]
      exact (e.symm _).property
    have m := interior_mono gs (go.interior_eq.symm ▸ mem)
    rw [interior_closedBall _ one_ne_zero,mem_ball,dist_zero_right] at m
    exact m
  · intro hz
    exact interior_mono fs (op.interior_eq.symm ▸ (show (e z).val ∈ f '' ball (0:ℂ) 1 from
      ⟨z.val,by rwa [mem_ball,dist_zero_right],fe z⟩))


/-- The interior levels of every embedded annulus on a Hausdorff
surface are ambient interior points; no sphere or compactness hypothesis
on the ambient surface is required. -/
theorem surface_annulus_inner {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {A : Set S} (e : Circle × I ≃ₜ A)
    (z : Circle) (t : I) (h0 : 0 < t.val) (h1 : t.val < 1) :
    (e (z,t)).val ∈ interior A := by
  classical
  let V : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < 2}
  have vo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let n (w : V) : ({0}ᶜ : Set ℂ) := ⟨w.val,fun h => by
    have hn := w.property.1
    change 1 < ‖w.val‖ at hn
    rw [h,norm_zero] at hn
    norm_num at hn⟩
  let l (w : V) : Circle × I :=
    ((homeomorphUnitSphereProd ℂ (n w)).1,
      ⟨‖w.val‖-1,by have h := w.property; change 1 < ‖w.val‖ ∧ ‖w.val‖ < 2 at h; constructor <;> linarith [h.1,h.2]⟩)
  have cl : Continuous l := by
    apply Continuous.prodMk
    · exact continuous_fst.comp ((homeomorphUnitSphereProd ℂ).continuous.comp
        (continuous_subtypeVal.subtype_mk _))
    · exact (continuous_norm.comp continuous_subtypeVal |>.sub continuous_const).subtype_mk _
  have li : Injective l := by
    intro a b h
    have eq1 := congrArg Prod.fst h
    have eq2 := congrArg (fun x : Circle × I => x.2.val) h
    change ‖a.val‖-1 = ‖b.val‖-1 at eq2
    have eq' : homeomorphUnitSphereProd ℂ (n a) = homeomorphUnitSphereProd ℂ (n b) :=
      Prod.ext eq1 (Subtype.ext (by
        rw [homeomorphUnitSphereProd_apply_snd_coe,homeomorphUnitSphereProd_apply_snd_coe]
        change ‖a.val‖ = ‖b.val‖; linarith))
    exact Subtype.ext (congrArg (fun x : ({0}ᶜ : Set ℂ) => x.val) ((homeomorphUnitSphereProd ℂ).injective eq'))
  let F (w : ℂ) := if hw : w ∈ V then (e (l ⟨w,hw⟩)).val else (e (z,t)).val
  have Fe (w : V) : F w.val = (e (l w)).val := by dsimp [F]; rw [dite_eq_left w.property]
  have cF : ContinuousOn F V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp (e.continuous.comp cl)).congr (fun w => (Fe w).symm)
  have iF : InjOn F V := by
    intro a ha b hb eq
    exact congrArg Subtype.val (li (e.injective (Subtype.ext
      ((Fe ⟨a,ha⟩).symm.trans (eq.trans (Fe ⟨b,hb⟩))))))
  have op := plane_surface_open vo cF iF
  let w := (1+t.val) • (z:ℂ)
  have wn : ‖w‖ = 1+t.val := by
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+t.val),
      Circle.norm_coe,mul_one]
  have wv : w ∈ V := by change 1 < ‖w‖ ∧ ‖w‖ < 2; rw [wn]; constructor <;> linarith
  have wl : l ⟨w,wv⟩ = (z,t) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [show ((l ⟨w,wv⟩).1 : ℂ) =
        ((homeomorphUnitSphereProd ℂ (n ⟨w,wv⟩)).1 : ℂ) from rfl,
        homeomorphUnitSphereProd_apply_fst_coe]
      change ‖w‖⁻¹ • ((1+t.val) • (z:ℂ)) = z.val
      rw [wn,inv_smul_smul₀ (by linarith : 1+t.val ≠ 0)]
    · apply Subtype.ext
      change ‖w‖-1 = t.val
      rw [wn]; ring
  have mem : (e (z,t)).val ∈ F '' V := ⟨w,wv,(Fe ⟨w,wv⟩).trans (congrArg (fun u => (e u).val) wl)⟩
  have sub : F '' V ⊆ A := by rintro _ ⟨u,hu,rfl⟩; rw [Fe ⟨u,hu⟩]; exact (e _).property
  exact interior_mono sub (op.interior_eq.symm ▸ mem)

/-- A closed embedded annulus can meet its ambient frontier only at
its end levels. -/
theorem surface_annulus_frontier {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {A : Set S} (e : Circle × I ≃ₜ A)
    (x : A) (hx : x.val ∈ frontier A) : (e.symm x).2 = 0 ∨ (e.symm x).2 = 1 := by
  by_contra! bad
  have h0 : 0 < (e.symm x).2.val := lt_of_le_of_ne (e.symm x).2.property.1
    (fun h => bad.1 (Subtype.ext h.symm))
  have h1 : (e.symm x).2.val < 1 := lt_of_le_of_ne (e.symm x).2.property.2
    (fun h => bad.2 (Subtype.ext h))
  exact hx.2 (by simpa only [Prod.mk.eta,e.apply_symm_apply] using
    surface_annulus_inner e (e.symm x).1 (e.symm x).2 h0 h1)


/-- Both end level circles of an embedded compact annulus are actually
on its ambient frontier. The inverse radial parameter would otherwise
map an open surface neighborhood into the closed radial band, touching
its edge. -/
theorem surface_annulus_end_frontier {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {A : Set S} (e : Circle × I ≃ₜ A)
    (z : Circle) (t : I) (end' : t = 0 ∨ t = 1) : (e (z,t)).val ∈ frontier A := by
  classical
  let k (u : Circle × I) : ℂ := (1+u.2.val) • (u.1:ℂ)
  have kn (u : Circle × I) : ‖k u‖ = 1+u.2.val := by
    rw [show k u = _ from rfl,norm_smul,Real.norm_of_nonneg (by linarith [u.2.property.1] : 0 ≤ 1+u.2.val),
      Circle.norm_coe,mul_one]
  have ck : Continuous k := by unfold k; fun_prop
  have ki : Injective k := by
    intro a b eq
    have hn := congrArg norm eq
    rw [kn,kn] at hn
    have e2 : a.2 = b.2 := Subtype.ext (by linarith)
    have e1 : a.1 = b.1 := by
      apply Subtype.ext
      change (1+a.2.val) • (a.1:ℂ) = (1+b.2.val) • (b.1:ℂ) at eq
      rw [← e2] at eq
      exact smul_right_injective ℂ (by linarith [a.2.property.1] : 1+a.2.val ≠ 0) eq
    exact Prod.ext e1 e2
  refine ⟨subset_closure (e _).property,?_⟩
  intro hi
  let g (x : S) : ℂ := if hx : x ∈ A then k (e.symm ⟨x,hx⟩) else 0
  have ge (x : A) : g x.val = k (e.symm x) := by dsimp [g]; rw [dite_eq_left x.property]
  let K : interior A → A := fun x => ⟨x.val,interior_subset x.property⟩
  have cg : ContinuousOn g (interior A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ck.comp (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).congr
      (fun x => (ge (K x)).symm)
  have gi : InjOn g (interior A) := by
    intro a ha b hb eq
    exact congrArg Subtype.val (e.symm.injective (ki
      ((ge ⟨a,interior_subset ha⟩).symm.trans (eq.trans (ge ⟨b,interior_subset hb⟩)))))
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  have op := surface_invariance_of_domain isOpen_interior cg gi
  have sub : g '' interior A ⊆ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} := by
    rintro _ ⟨x,hx,rfl⟩
    rw [ge (⟨x,interior_subset hx⟩ : A)]
    change 1 ≤ ‖k (e.symm ⟨x,interior_subset hx⟩)‖ ∧ ‖k (e.symm ⟨x,interior_subset hx⟩)‖ ≤ 2
    rw [kn]
    exact ⟨by linarith [(e.symm ⟨x,interior_subset hx⟩).2.property.1],
      by linarith [(e.symm ⟨x,interior_subset hx⟩).2.property.2]⟩
  have mem : k (z,t) ∈ g '' interior A := ⟨_,hi,(ge (e (z,t))).trans (congrArg k (e.symm_apply_apply _))⟩
  obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds mem)
  let δ := min (r/2) (1/2)
  have dp : 0 < δ := lt_min (by positivity) (by norm_num)
  have dr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have d1 : δ ≤ 1/2 := min_le_right _ _
  rcases end' with rfl|rfl
  · let w : ℂ := (1-δ) • (z:ℂ)
    have near : w ∈ ball (k (z,0)) r := by
      rw [mem_ball,dist_eq_norm]
      change ‖(1-δ) • (z:ℂ) - (1+(0:ℝ)) • (z:ℂ)‖ < r
      rw [← sub_smul,show (1-δ)-(1+0) = -δ by ring,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos dp,Circle.norm_coe,mul_one]
      exact dr
    have h := (sub (rs near)).1
    change 1 ≤ ‖w‖ at h
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-δ),Circle.norm_coe,mul_one] at h
    linarith
  · let w : ℂ := (2+δ) • (z:ℂ)
    have near : w ∈ ball (k (z,1)) r := by
      rw [mem_ball,dist_eq_norm]
      change ‖(2+δ) • (z:ℂ) - (1+(1:ℝ)) • (z:ℂ)‖ < r
      rw [← sub_smul,show (2+δ)-(1+1) = δ by ring,norm_smul,Real.norm_of_nonneg dp.le,Circle.norm_coe,mul_one]
      exact dr
    have h := (sub (rs near)).2
    change ‖w‖ ≤ 2 at h
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 2+δ),Circle.norm_coe,mul_one] at h
    linarith

end Surface.Disk
end
