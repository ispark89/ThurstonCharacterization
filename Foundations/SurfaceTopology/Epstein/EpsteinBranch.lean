/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.ProperLine
public import Foundations.SurfaceTopology.Disk.DiskNeighborhood

/-! # The two boundaries of a planar strip cannot have another branch -/
@[expose] public section
open Surface.Covering Surface.Disk
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

/-- An open real coordinate cannot take a local minimum in the plane. -/
private theorem no_min {F : ℂ → ℝ} (op : IsOpenMap F)
    {x : ℂ} {A : Set ℂ} (m : x ∈ A) (o : IsOpen A) (h : ∀ z ∈ A, F x ≤ F z) : False := by
  have s : F x ∈ closure (Iio (F x)) := by rw [closure_Iio]; exact le_rfl
  obtain ⟨_,⟨z,b,rfl⟩,lt⟩ := _root_.mem_closure_iff.mp s _ (op A o) (mem_image_of_mem F m)
  exact (not_lt.mpr (h z b)) lt

private theorem positive_disk {F : ℂ → ℝ} (cf : Continuous F) (op : IsOpenMap F)
    (e : ℂ ≃ₜ ℂ) (bd : ∀ z, ‖e z‖ = 1 → 0 ≤ F z) :
    ∀ z, ‖e z‖ < 1 → 0 < F z := by
  let A := e ⁻¹' closedBall (0:ℂ) 1
  have k : IsCompact A := e.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
  have m : e.symm 0 ∈ A := by simp [A]
  have inside : IsOpen {z | ‖e z‖ < 1} := isOpen_lt e.continuous.norm continuous_const
  have sub {z} (h : ‖e z‖ < 1) : z ∈ A := mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le)
  obtain ⟨x,hx,mn⟩ := k.exists_isMinOn ⟨_,m⟩ cf.continuousOn
  have eq : ‖e x‖ = 1 := by
    have h : ‖e x‖ ≤ 1 := by simpa [A] using hx
    exact h.eq_or_lt.resolve_right fun sm => no_min op (x := x) sm inside
      (fun _ b => mn (sub b))
  intro z hz
  exact ((bd x eq).trans (mn (sub hz))).eq_or_lt.resolve_left fun a =>
    no_min op (x := z) hz inside fun y hy => a ▸ (bd x eq).trans (mn (sub hy))

/-- Points sufficiently near the line in the same positive component
can be joined locally without touching the line. -/
private theorem positive_patch {u : ℝ → ℂ} (hu : IsClosedEmbedding u)
    {P A : Set ℂ} (pos : IsConnected P) (avoid : Disjoint P (range u))
    {x : ℂ} (n : A ∈ 𝓝 x) :
    ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ A ∧ Disjoint T (range u) ∧
      ∀ᶠ z in 𝓝 x, z ∈ P → z ∈ T := by
  obtain ⟨g,hg⟩ := proper_line_straightening hu
  have zero (z : ℂ) : z ∈ range u ↔ (g z).im = 0 := by
    rw [← g.injective.mem_set_image,hg]
    constructor
    · rintro ⟨r,hr⟩
      rw [← hr,Complex.ofReal_im]
    · intro h
      exact ⟨(g z).re,Complex.ext (by simp) (by simpa using h.symm)⟩
  have ex : ∃ B : Set ℂ, Convex ℝ B ∧ (∀ z ∈ B, z.im ≠ 0) ∧ ∀ z ∈ P, g z ∈ B := by
    let C := {y | (g y).im < 0}
    let D := {y | 0 < (g y).im}
    have sub : P ⊆ C ∪ D := fun z hz =>
      lt_or_gt_of_ne (fun e => disjoint_left.mp avoid hz ((zero z).mpr e))
    have o := Complex.continuous_im.comp g.continuous
    by_cases m : (P ∩ C).Nonempty
    · have h : P ⊆ C := pos.isPreconnected.subset_left_of_subset_union
        (isOpen_lt o continuous_const) (isOpen_lt continuous_const o)
        (disjoint_left.mpr fun _ b c => (not_lt.mpr (le_of_lt b)) c) sub m
      exact ⟨_,convex_halfSpace_im_lt 0,fun _ b => ne_of_lt b,fun _ b => h b⟩
    exact ⟨_,convex_halfSpace_im_gt 0,fun _ b => ne_of_gt b,
      fun z h => (sub h).resolve_left (fun c => m ⟨z,h,c⟩)⟩
  obtain ⟨B,cb,bz,pb⟩ := ex
  have b : g.symm ⁻¹' A ∈ 𝓝 (g x) :=
    g.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [g.symm_apply_apply])
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp b
  let R := ball (g x) r ∩ B
  refine ⟨g.symm '' R,((convex_ball _ _).inter cb).isPreconnected.image _
    g.symm.continuous.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨z,m,rfl⟩
    exact s m.1
  · apply disjoint_left.mpr
    rintro _ ⟨z,m,rfl⟩ h
    exact bz z m.2 (by simpa using (zero _).mp h)
  · filter_upwards [g.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ hr)] with z h p
    exact ⟨g z,⟨h,pb z p⟩,g.symm_apply_apply _⟩

private theorem stays_inside {J A : Set ℂ} {R : ℂ → ℝ} (c : Continuous R)
    (bd : ∀ z, z ∈ J ↔ R z = 1) (a : IsPreconnected A) (dis : Disjoint A J)
    {x : ℂ} (m : x ∈ A) (sm : R x < 1) : ∀ z ∈ A, R z < 1 := by
  intro z hz
  by_contra! h
  obtain ⟨y,hy,e⟩ := a.intermediate_value m hz c.continuousOn (show 1 ∈ _ from ⟨sm.le,h⟩)
  exact disjoint_left.mp dis hy ((bd y).mpr e)

/-- A path from a proper line to another line on its positive side
has a connected positive tail whose closure meets the first line. -/
private theorem access_positive {u : ℝ → ℂ} {O : Set ℂ} {F : ℂ → ℝ}
    (cf : Continuous F) (zero : ∀ z, z ∈ range u ↔ F z = 0)
    (o : IsOpen O) (c : IsConnected O) (s : range u ⊆ O)
    {w : ℂ} (h : w ∈ O) (p : 0 < F w) :
    ∃ (t : ℝ) (A K : Set ℂ), IsCompact K ∧ K ⊆ O ∧ A ⊆ interior K ∧
      w ∈ A ∧ IsPreconnected A ∧ (∀ z ∈ A, 0 < F z) ∧ u t ∈ closure A ∧ u t ∈ interior K := by
  obtain ⟨a,m⟩ := (o.isConnected_iff_isPathConnected.mp c).joinedIn _ (s (mem_range_self 0)) w h
  obtain ⟨K,k,inc,sub⟩ := exists_compact_between (isCompact_range a.continuous) o
    (range_subset_iff.mpr m)
  let B := (F ∘ a) ⁻¹' {0}
  have kb : IsCompact B := (isClosed_singleton.preimage (cf.comp a.continuous)).isCompact
  obtain ⟨r,hr,lr⟩ := kb.exists_isGreatest
    ⟨0,show F (a 0) = 0 by rw [a.source]; exact (zero _).mp (mem_range_self _)⟩
  obtain ⟨t,e⟩ := (zero (a r)).mpr hr
  have sm : r < 1 := lt_of_le_of_ne (show r ≤ 1 from r.property.2) fun eq =>
    p.ne' (by rw [← a.target,← eq]; exact hr)
  have con : IsPreconnected (a '' Ioi r) := isPreconnected_Ioi.image _ a.continuous.continuousOn
  have wm : w ∈ a '' Ioi r := ⟨1,sm,a.target⟩
  refine ⟨t,_,K,k,sub,(image_subset_range a _).trans inc,wm,con,?_,?_,?_⟩
  · intro z hz
    by_contra! le
    obtain ⟨y,⟨v,hv,rfl⟩,eq⟩ := con.intermediate_value hz wm cf.continuousOn
      (show 0 ∈ _ from ⟨le,p.le⟩)
    exact (not_le.mpr hv) (lr (show v ∈ B from eq))
  · rw [e]
    refine image_closure_subset_closure_image a.continuous ⟨r,?_,rfl⟩
    apply closure_mono (show Ioc r 1 ⊆ Ioi r from Ioc_subset_Ioi_self)
    rw [closure_Ioc sm.ne]
    exact ⟨le_rfl,sm.le⟩
  · rw [e]
    exact inc (mem_range_self _)

/-- A positive strip approximated on compact sets by Jordan rectangles
has no further proper line on the same side accessible across the strip.
The actual separation argument only needs the openness of the coordinate
and connectedness of its positive side. -/
theorem no_planar_branch {u v w : ℝ → ℂ}
    (hu : IsClosedEmbedding u) (_hv : IsClosedEmbedding v) (hw : IsClosedEmbedding w)
    (_uv : Disjoint (range u) (range v)) (_uw : Disjoint (range u) (range w))
    (_vw : Disjoint (range v) (range w)) {F : ℂ → ℝ}
    (cf : Continuous F) (op : IsOpenMap F) (zero : ∀ z, z ∈ range u ↔ F z = 0)
    (_neg : IsConnected {z | F z < 0}) (pos : IsConnected {z | 0 < F z})
    (_vp : ∀ z ∈ range v, 0 < F z) (wp : ∀ z ∈ range w, 0 < F z)
    (same : ∃ O : Set ℂ, IsOpen O ∧ IsConnected O ∧ Disjoint O (range v) ∧
      range u ⊆ O ∧ range w ⊆ O)
    (rect : ∀ K : Set ℂ, IsCompact K → ∀ t : ℝ, ∃ j : ℝ → ℂ,
      Simple j ∧ u t ∈ range j ∧ Disjoint (range j) (range w) ∧
      range j ∩ K ⊆ range u ∪ range v ∧ (∀ z ∈ range j, 0 ≤ F z)) : False := by
  obtain ⟨O,o,c,dv,su,sw⟩ := same
  have w0 : w 0 ∈ range w := mem_range_self _
  obtain ⟨t,A,K,k,sub,ak,m,con,p,cl,h⟩ :=
    access_positive cf zero o c su (sw w0) (wp _ w0)
  have off : Disjoint {z | 0 < F z} (range u) :=
    disjoint_left.mpr fun z hz r => (show 0 < F z from hz).ne' ((zero _).mp r)
  obtain ⟨T,ct,tk,dt,near⟩ := positive_patch hu pos off (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨j,hj,mem,dis,inc,n⟩ := rect K k t
  obtain ⟨e,eq⟩ := round_plane_jordan hj.circle
  have bd (z : ℂ) : z ∈ range j ↔ ‖e z‖ = 1 := by
    rw [← e.injective.mem_set_image,eq,mem_sphere_zero_iff_norm]
  have avoid {B : Set ℂ} (b : B ⊆ K) (d : Disjoint B (range u)) :
      Disjoint B (range j) := by
    refine disjoint_left.mpr fun z hz r => ?_
    exact (inc ⟨r,b hz⟩).elim (disjoint_left.mp d hz) (disjoint_left.mp dv (sub (b hz)))
  have clear : Disjoint A (range j) :=
    avoid (ak.trans interior_subset) (off.mono_left (fun z hz => p z hz))
  have edge : u t ∈ closure (e ⁻¹' ball (0:ℂ) 1) := by
    rw [← e.preimage_closure,closure_ball _ one_ne_zero,mem_preimage,mem_closedBall,
      dist_zero_right,(bd _).mp mem]
  obtain ⟨x,bx,ix⟩ := ((mem_closure_iff_frequently.mp edge).and_eventually near).exists
  have sm : ‖e x‖ < 1 := by simpa using bx
  have px := positive_disk cf op e (fun z a => n _ ((bd _).mpr a)) x sm
  have tin := stays_inside e.continuous.norm bd ct (avoid tk dt) (ix px) sm
  obtain ⟨y,ay,iy⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually near).exists
  have ain := stays_inside e.continuous.norm bd con clear ay (tin y (iy (p y ay)))
  have win := stays_inside e.continuous.norm bd
    (isPreconnected_range hw.continuous) dis.symm w0 (ain _ m)
  have all : w ⁻¹' (e ⁻¹' closedBall (0:ℂ) 1) = univ := by
    apply eq_univ_of_forall
    intro t
    exact ball_subset_closedBall (show e (w t) ∈ ball (0:ℂ) 1 from by
      rw [mem_ball,dist_zero_right]; exact win _ (mem_range_self _))
  have k := hw.isCompact_preimage (e.isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall (0:ℂ) 1))
  rw [all] at k
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) (isCompact_univ_iff.mp k)

end Surface.Epstein
end
#print axioms Surface.Epstein.no_planar_branch

