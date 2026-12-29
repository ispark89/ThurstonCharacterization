/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.SurfaceAnnulus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
open Surface.Bigon Surface.Disk Surface.Curves
/-! # A neighborhood of an embedded topological annulus

A compact annulus has the same inward-neighborhood construction as
a disk. Near an end point, a small convex cap of its planar radial
model is a disk. Apply the already-proved disk moves locally and
use a finite subcover of the annulus frontier. -/
open Set Function Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Annulus

abbrev RadialBand := {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}

/-- Radial coordinates on a closed circular annulus. -/
def radialBandHomeomorph : Circle × I ≃ₜ RadialBand := by
  let k (u : Circle × I) : ℂ := (1+u.2.val) • (u.1:ℂ)
  have kn (u : Circle × I) : ‖k u‖ = 1+u.2.val := by
    rw [show k u = _ from rfl,norm_smul,Real.norm_of_nonneg (by linarith [u.2.property.1] : 0 ≤ 1+u.2.val),
      Circle.norm_coe,mul_one]
  let F (u : Circle × I) : RadialBand := ⟨k u,by
    change 1 ≤ ‖k u‖ ∧ ‖k u‖ ≤ 2
    rw [kn]; constructor <;> linarith [u.2.property.1,u.2.property.2]⟩
  have ck : Continuous F := (show Continuous k by unfold k; fun_prop).subtype_mk _
  have ki : Injective F := by
    intro a b eq'
    have eq := congrArg Subtype.val eq'
    change k a = k b at eq
    have hn := congrArg norm eq
    rw [kn,kn] at hn
    have e2 : a.2 = b.2 := Subtype.ext (by linarith)
    have e1 : a.1 = b.1 := by
      apply Subtype.ext
      change (1+a.2.val) • (a.1:ℂ) = (1+b.2.val) • (b.1:ℂ) at eq
      rw [← e2] at eq
      exact smul_right_injective ℂ (by linarith [a.2.property.1] : 1+a.2.val ≠ 0) eq
    exact Prod.ext e1 e2
  have sur : Surjective F := by
    intro w
    have hp : 0 < ‖w.val‖ := zero_lt_one.trans_le w.property.1
    let z : Circle := ⟨‖w.val‖⁻¹ • w.val,by
      change ‖w.val‖⁻¹ • w.val ∈ sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
      exact inv_mul_cancel₀ hp.ne'⟩
    let t : I := ⟨‖w.val‖-1,by constructor <;> linarith [w.property.1,w.property.2]⟩
    refine ⟨(z,t),Subtype.ext ?_⟩
    change (1+(‖w.val‖-1)) • (‖w.val‖⁻¹ • w.val) = w.val
    rw [show 1+(‖w.val‖-1) = ‖w.val‖ by ring,smul_inv_smul₀ hp.ne']
  exact (show Continuous (Equiv.ofBijective F ⟨ki,sur⟩) from ck).homeoOfEquivCompactToT2

theorem radialBandHomeomorph_val (u : Circle × I) :
    (radialBandHomeomorph u).val = (1+u.2.val) • (u.1:ℂ) := rfl

/-- A point on the outer end of a radial band has a compact convex
disk cap, and the cap contains a relative neighborhood of the point. -/
private theorem radial_outer_cap (p : RadialBand) (pn : ‖p.val‖ = 2) :
    ∃ K : Set ℂ, IsCompact K ∧ Nonempty (UnitDisk ≃ₜ K) ∧
      K ⊆ RadialBand ∧ RadialBand ∩ ball p.val (1/2) ⊆ K := by
  let K := closedBall (0:ℂ) 2 ∩ closedBall p.val (1/2)
  have kc : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have kv : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have ki : interior K = ball (0:ℂ) 2 ∩ ball p.val (1/2) := by
    rw [show K = _ from rfl,interior_inter,interior_closedBall _ (by norm_num : (2:ℝ) ≠ 0),
      interior_closedBall _ (by norm_num : (1/2:ℝ) ≠ 0)]
  have kn : (interior K).Nonempty := by
    refine ⟨(7/8:ℝ) • p.val,?_⟩
    rw [ki]
    constructor
    · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7/8),pn]
      norm_num
    · rw [mem_ball,dist_eq_norm,show (7/8:ℝ) • p.val - p.val = ((7/8:ℝ)-1) • p.val by module,
        norm_smul,Real.norm_eq_abs,pn]
      norm_num
  obtain ⟨h,_,he,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall kv kn kc.isBounded
  rw [kc.isClosed.closure_eq] at he
  refine ⟨K,kc,⟨((h.image K).trans (Homeomorph.setCongr he)).symm⟩,?_,?_⟩
  · intro w hw
    have hi : ‖w‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hw.1
    have near : ‖p.val-w‖ ≤ 1/2 := by rw [← dist_eq_norm,dist_comm]; exact hw.2
    have sum := norm_add_le (p.val-w) w
    rw [sub_add_cancel,pn] at sum
    exact ⟨by linarith,hi⟩
  · rintro w ⟨hw,hp⟩
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hw.2,ball_subset_closedBall hp⟩

/-- Local inward move at an arbitrary annulus frontier point. -/
theorem annulus_local_inward {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {A O : Set S} (e : Circle × I ≃ₜ A)
    (oo : IsOpen O) {x : S} (xo : x ∈ O) (xf : x ∈ frontier A) :
    ∃ h : S ≃ₜ S, MapsTo h A A ∧ (∀ y ∉ O, h y = y) ∧ h x ∈ interior A ∧
      ∀ y ∈ frontier A, h y = y ∨ h y ∈ interior A := by
  have ac : IsCompact A := isCompact_iff_compactSpace.mpr e.compactSpace
  have xa : x ∈ A := ac.isClosed.closure_eq ▸ xf.1
  let X : A := ⟨x,xa⟩
  have ends := surface_annulus_frontier e X xf
  let flip := (Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph
  obtain ⟨E,outer⟩ : ∃ E : Circle × I ≃ₜ A, (E.symm X).2 = 1 := by
    rcases ends with h|h
    · refine ⟨flip.trans e,?_⟩
      change σ (e.symm X).2 = 1
      rw [h,unitInterval.symm_zero]
    · exact ⟨e,h⟩
  let G := radialBandHomeomorph.symm.trans E
  let p := G.symm X
  have pe : (G p).val = x := congrArg Subtype.val (G.apply_symm_apply X)
  have pn : ‖p.val‖ = 2 := by
    change ‖(radialBandHomeomorph (E.symm X)).val‖ = 2
    rw [radialBandHomeomorph_val,norm_smul,outer]
    simp [Circle.norm_coe]
    norm_num
  obtain ⟨K,kc,⟨H⟩,ks,cap⟩ := radial_outer_cap p pn
  let j (w : K) : S := (G ⟨w.val,ks w.property⟩).val
  have cj : Continuous j := continuous_subtypeVal.comp (G.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have ji : Injective j := fun u v h => Subtype.ext
    (congrArg (fun w : RadialBand => w.val) (G.injective (Subtype.ext h)))
  let : CompactSpace K := isCompact_iff_compactSpace.mp kc
  let B := range j
  let R := DiskRegion.of_homeomorph (H.trans (cj.isClosedEmbedding ji).isEmbedding.toHomeomorph)
  have bs : B ⊆ A := by rintro _ ⟨w,rfl⟩; exact (G _).property
  have px : p.val ∈ K := cap ⟨p.property,mem_ball_self (by norm_num)⟩
  have xb : x ∈ B := ⟨⟨p.val,px⟩,pe⟩
  have bf : x ∈ frontier B := ⟨subset_closure xb,fun h => xf.2 (interior_mono bs h)⟩
  let L : Set RadialBand := Subtype.val ⁻¹' (ball p.val (1/2))ᶜ
  have lc : IsClosed L := isOpen_ball.isClosed_compl.preimage continuous_subtypeVal
  let F : RadialBand → S := fun w => (G w).val
  have cF : Continuous F := continuous_subtypeVal.comp G.continuous
  let : CompactSpace RadialBand := radialBandHomeomorph.compactSpace
  let U := O ∩ (F '' L)ᶜ
  have uc : IsOpen U := oo.inter (lc.isCompact.image cF).isClosed.isOpen_compl
  have xu : x ∈ U := by
    refine ⟨xo,?_⟩
    rintro ⟨w,hw,eq⟩
    have h : w = p := G.injective (Subtype.ext (eq.trans pe.symm))
    subst w
    exact hw (mem_ball_self (by norm_num))
  have cap' : A ∩ U ⊆ B := by
    intro y hy
    let w := G.symm ⟨y,hy.1⟩
    have eq : F w = y := congrArg Subtype.val (G.apply_symm_apply _)
    have b : w.val ∈ ball p.val (1/2) := by
      by_contra h
      exact hy.2.2 ⟨w,h,eq⟩
    exact ⟨⟨w.val,cap ⟨w.property,b⟩⟩,eq⟩
  let φ := (chartAt Plane x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  obtain ⟨h,hb,fix,hi,hf⟩ := disk_local_inward R uc xu bf φ (mem_chart_source Plane x)
  refine ⟨h,?_,fun y hy => fix y (fun q => hy q.1),interior_mono bs hi,?_⟩
  · intro y hy
    by_cases yu : y ∈ U
    · exact bs (hb (cap' ⟨hy,yu⟩))
    · rwa [fix y yu]
  · intro y hy
    by_cases yu : y ∈ U
    · have yb := cap' ⟨ac.isClosed.closure_eq ▸ hy.1,yu⟩
      have fy : y ∈ frontier B := ⟨subset_closure yb,fun b => hy.2 (interior_mono bs b)⟩
      exact (hf y fy).imp_right (fun h => interior_mono bs h)
    · exact Or.inl (fix y yu)

/-- A compact embedded annulus is contained in the interior of a larger
embedded annulus in any open neighborhood. -/
theorem surface_annulus_neighborhood {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {A O : Set S} (e : Circle × I ≃ₜ A)
    (oo : IsOpen O) (ao : A ⊆ O) :
    ∃ A' : Set S, Nonempty (Circle × I ≃ₜ A') ∧ A ⊆ interior A' ∧ A' ⊆ O := by
  have ac : IsCompact A := isCompact_iff_compactSpace.mpr e.compactSpace
  have acl := ac.isClosed
  have front : frontier A ⊆ A := fun x hx => acl.closure_eq ▸ hx.1
  obtain ⟨h,ha,off,hf,_⟩ := inward_moves_on_compact
    (ac.of_isClosed_subset isClosed_frontier front) (Subset.rfl : frontier A ⊆ frontier A)
    (fun x hx _ => annulus_local_inward e oo (ao (front hx)) hx)
  let A' := h ⁻¹' A
  have all : MapsTo h A (interior A) := by
    intro x hx
    by_cases hi : x ∈ interior A
    · exact interior_mono ha.image_subset (h.image_interior A ▸ mem_image_of_mem h hi)
    · exact hf ⟨subset_closure hx,hi⟩
  have eq : h.symm '' A = A' := congrFun h.image_symm A
  refine ⟨A',⟨e.trans ((h.symm.image A).trans (Homeomorph.setCongr eq))⟩,?_,?_⟩
  · rw [← h.preimage_interior]
    exact all
  · intro y hy
    by_contra n
    exact n (ao (by simpa only [A',mem_preimage,off y n] using hy))


/-- Any embedded circle in the interior of an embedded annulus is
bicollared: transport it to the open planar radial band, round it
by Jordan–Schönflies, then restrict the radial collar to that band. -/
theorem circle_bicollar_inside_annulus {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {A C : Set S} (e : Circle × I ≃ₜ A)
    (hc : Nonempty (C ≃ₜ Circle)) (sub : C ⊆ interior A) : Bicollar C := by
  let H := radialBandHomeomorph.symm.trans e
  let j (x : C) : ℂ := (H.symm ⟨x.val,interior_subset (sub x.property)⟩).val
  have cj : Continuous j := continuous_subtypeVal.comp (H.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have ji : Injective j := fun x y h => Subtype.ext (congrArg (fun w : A => w.val) (H.symm.injective (Subtype.ext h)))
  let : CompactSpace C := hc.some.symm.compactSpace
  let J := range j
  have hj : Nonempty (J ≃ₜ Circle) := ⟨(cj.isClosedEmbedding ji).isEmbedding.toHomeomorph.symm.trans hc.some⟩
  let V : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}
  have vo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have jv : J ⊆ V := by
    rintro _ ⟨x,rfl⟩
    let a : A := ⟨x.val,interior_subset (sub x.property)⟩
    let t := (e.symm a).2
    have no : ¬ (t = 0 ∨ t = 1) := by
      intro h
      have fr := surface_annulus_end_frontier e (e.symm a).1 t h
      have eq : e ((e.symm a).1,t) = a := e.apply_symm_apply _
      rw [eq] at fr
      exact fr.2 (sub x.property)
    have n : ‖j x‖ = 1+t.val := by
      change ‖(radialBandHomeomorph (e.symm a)).val‖ = _
      rw [radialBandHomeomorph_val,norm_smul,Real.norm_of_nonneg (by linarith [t.property.1] : 0 ≤ 1+t.val),
        Circle.norm_coe,mul_one]
    change 1 < ‖j x‖ ∧ ‖j x‖ < 2
    rw [n]
    have t0 : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => no (Or.inl (Subtype.ext h.symm)))
    have t1 : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => no (Or.inr (Subtype.ext h)))
    constructor <;> linarith
  obtain ⟨r,round⟩ := round_plane_jordan hj
  let F (w : Circle × ℝ) := r.symm (Real.exp w.2 • (w.1:ℂ))
  have cF : Continuous F := r.symm.continuous.comp ((Real.continuous_exp.comp continuous_snd).smul
    (continuous_subtypeVal.comp continuous_fst))
  have iF : Injective F := by
    intro a b eq
    have h := r.symm.injective eq
    change Real.exp a.2 • (a.1:ℂ) = Real.exp b.2 • (b.1:ℂ) at h
    have n := congrArg norm h
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe,Circle.norm_coe,mul_one,mul_one] at n
    have eq2 := Real.exp_injective n
    rw [← eq2] at h
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ (Real.exp_pos _).ne' h)) eq2
  have zero (z : Circle) : F (z,0) ∈ J := by
    change r.symm (Real.exp 0 • (z:ℂ)) ∈ J
    rw [Real.exp_zero,one_smul,← r.injective.mem_set_image,round,r.apply_symm_apply]
    exact z.property
  obtain ⟨U,W,_,wo,hu,hw,cover⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0:ℝ)))
    (vo.preimage cF) (by rintro ⟨z,t⟩ ⟨_,(ht : t = 0)⟩; change F (z,t) ∈ V; rw [ht]; exact jv (zero z))
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp (wo.mem_nhds (hw (mem_singleton _)))
  let q (t : ℝ) := δ / Real.pi * Real.arctan t
  have cq : Continuous q := continuous_const.mul Real.continuous_arctan
  have qi : Injective q := fun s t h =>
    Real.arctan_injective (mul_left_cancel₀ (div_pos dp Real.pi_pos).ne' h)
  have q0 : q 0 = 0 := by simp [q]
  have qb (t : ℝ) : q t ∈ ball 0 δ := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    change |δ / Real.pi * Real.arctan t| < δ
    rw [abs_mul,abs_of_pos (div_pos dp Real.pi_pos)]
    have h := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan t,Real.arctan_lt_pi_div_two t⟩
    have lt := mul_lt_mul_of_pos_left h (div_pos dp Real.pi_pos)
    have eq : δ / Real.pi * (Real.pi / 2) = δ/2 := by field_simp
    rw [eq] at lt
    linarith
  let K (w : Circle × ℝ) := F (w.1,q w.2)
  have cK : Continuous K := cF.comp (continuous_fst.prodMk (cq.comp continuous_snd))
  have iK : Injective K := fun s t h => by
    obtain ⟨a,b⟩ := Prod.mk.inj (iF h)
    exact Prod.ext a (qi b)
  have kv (w : Circle × ℝ) : K w ∈ V := cover ⟨hu trivial,near (qb _)⟩
  have kb (w : Circle × ℝ) : K w ∈ RadialBand := ⟨(kv w).1.le,(kv w).2.le⟩
  let G : ContinuousMap (Circle × ℝ) S :=
    ⟨fun w => (H ⟨K w,kb w⟩).val, continuous_subtypeVal.comp (H.continuous.comp (cK.subtype_mk _))⟩
  have iG : Injective G := fun s t h => iK
    (congrArg Subtype.val (H.injective (Subtype.ext h)))
  refine ⟨G,iG,?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    have eq : K (z,0) = F (z,0) := by change F (z,q 0) = _; rw [q0]
    have mem : K (z,0) ∈ J := eq.symm ▸ zero z
    obtain ⟨y,hy⟩ := mem
    have h : (⟨K (z,0),kb (z,0)⟩ : RadialBand) = H.symm ⟨y.val,interior_subset (sub y.property)⟩ :=
      Subtype.ext hy.symm
    change (H ⟨K (z,0),kb (z,0)⟩).val ∈ C
    rw [h,H.apply_symm_apply]
    exact y.property
  · intro hx
    have hj : r (j ⟨x,hx⟩) ∈ sphere (0:ℂ) 1 := round ▸ mem_image_of_mem r (mem_range_self _)
    let z : Circle := ⟨r (j ⟨x,hx⟩),hj⟩
    refine ⟨z,?_⟩
    have eq : K (z,0) = j ⟨x,hx⟩ := by
      change r.symm (Real.exp (q 0) • (z:ℂ)) = _
      rw [q0,Real.exp_zero,one_smul]
      exact r.symm_apply_apply _
    change (H ⟨K (z,0),kb (z,0)⟩).val = x
    rw [show (⟨K (z,0),kb (z,0)⟩ : RadialBand) = H.symm ⟨x,interior_subset (sub hx)⟩ from Subtype.ext eq,
      H.apply_symm_apply]

/-- The two boundaries of an embedded annulus are automatically
bicollared, even if their complementary sides in the surface
are noncompact. -/
theorem annulus_end_bicollar {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {A : Set S} (e : Circle × I ≃ₜ A) (t : I) :
    Bicollar (annulusLevel e t) := by
  obtain ⟨A',⟨E⟩,av,_⟩ := surface_annulus_neighborhood e isOpen_univ (subset_univ A)
  let f (z : Circle) : S := (e (z,t)).val
  have cf : Continuous f := continuous_subtypeVal.comp (e.continuous.comp (continuous_id.prodMk continuous_const))
  have fi : Injective f := fun x y h => congrArg Prod.fst (e.injective (Subtype.ext h))
  exact circle_bicollar_inside_annulus E ⟨(cf.isClosedEmbedding fi).isEmbedding.toHomeomorph.symm⟩
    (fun x hx => by obtain ⟨z,hz⟩ := hx; rw [← hz]; exact av (e (z,t)).property)

/-- The boundary circles of any unmarked embedded annulus on a
surface are ambient isotopic relative to the marked set. Neither
bicollars nor ambient frontier data are additional hypotheses. -/
theorem surface_annulus_boundary_isotopic_general {S : Type} [TopologicalSpace S]
    [T2Space S] [ChartedSpace Plane S] {A P : Set S}
    (e : Circle × I ≃ₜ A) (closed : IsClosed P) (dis : Disjoint A P) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e 1) :=
  surface_annulus_ends_isotopic_general e closed dis (annulus_end_bicollar e 0) (annulus_end_bicollar e 1)

set_option linter.unusedSectionVars false in
theorem surface_annulus_boundary_isotopic {S : Type} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ChartedSpace Plane S] {A P : Set S}
    (e : Circle × I ≃ₜ A) (closed : IsClosed P) (dis : Disjoint A P) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e 1) :=
  surface_annulus_boundary_isotopic_general e closed dis

end Surface.Annulus
end
