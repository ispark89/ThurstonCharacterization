/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Pants.Sides

@[expose] public section

/-! # Peripheral curves stay peripheral under pullback

Suppose an embedded circle avoids the postcritical set and has at most
one postcritical point on some side. Move the other marked
points away in a coordinate chart. A radial isotopy fixing the marks
now shrinks the circle into any prescribed neighborhood of one point.

Lift this isotopy across the branched covering. A connected lift of the
shrunken circle lies near one point in a finite fiber. There it cannot
separate two pairs of marked points. This contradicts essentiality,
which is preserved by the lifted ambient homeomorphism.
-/

open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold unitInterval
namespace Surface.Peripheral
noncomputable section
variable {R b : ℝ}

def den (R b : ℝ) (z : ℂ) := 1 + b * max 0 (R - ‖z‖)
/-- Radial adjustment supported on the disk of radius `R`. The radial
coordinate changes from `r` to `r / (1 + b * (R-r))` inside that disk. -/
def scale (R b : ℝ) (z : ℂ) := (den R b z)⁻¹ • z

theorem den_pos (hb : 0 < 1 + b*R) (z : ℂ) : 0 < den R b z := by
  unfold den
  rcases le_total R ‖z‖ with he|he
  · simp [max_eq_left (sub_nonpos.mpr he)]
  rw [max_eq_right (sub_nonneg.mpr he)]
  rcases le_total 0 b with hp|hp
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp (sub_nonneg.mpr he))
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hp (norm_nonneg z)]

theorem scale_fix (z : ℂ) (h : R ≤ ‖z‖) : scale R b z = z := by
  simp [scale, den, max_eq_left (sub_nonpos.mpr h)]

theorem scale_norm (hb : 0 < 1 + b*R) (z : ℂ) :
    ‖scale R b z‖ = ‖z‖ / den R b z := by
  rw [scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (den_pos hb z).le), div_eq_inv_mul]

theorem scale_inv {c : ℝ} (hb : 0 < 1 + b*R) (hc : c + b + b*c*R = 0)
    (z : ℂ) : scale R c (scale R b z) = z := by
  rcases le_total R ‖z‖ with he|he
  · rw [scale_fix _ he, scale_fix _ he]
  have pos := den_pos hb z
  have de : den R b z = 1 + b * (R - ‖z‖) := by
    rw [den,max_eq_right (sub_nonneg.mpr he)]
  have small : ‖scale R b z‖ ≤ R := by
    rw [scale_norm hb, div_le_iff₀ pos, de]
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr he)]
  have eq : den R c (scale R b z) * den R b z = 1 := by
    rw [den,max_eq_right (sub_nonneg.mpr small),scale_norm hb]
    field_simp
    rw [de]
    linear_combination (R - ‖z‖) * hc
  change (den R c (scale R b z))⁻¹ • (den R b z)⁻¹ • z = z
  rw [smul_smul, ← mul_inv, eq, inv_one, one_smul]

def scaleY (R b : ℝ) : Y → Y := OnePoint.map (scale R b)

theorem scaleY_inv {c : ℝ} (hb : 0 < 1 + b*R) (hc : c + b + b*c*R = 0)
    (z : Y) : scaleY R c (scaleY R b z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (scale_inv hb hc z)


theorem scale_cont (hR : 0 < R) {a : I → ℝ} (ca : Continuous a) (ha : ∀ t, 0 ≤ a t) :
    Continuous (fun p : I × Y => scaleY R (a p.1) p.2) := by
  have pos (t) : 0 < 1 + a t * R :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (ha t) hR.le)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,z⟩
  induction z using OnePoint.rec with
  | infty =>
    have cl := ((isCompact_closedBall (0:ℂ) R).image OnePoint.continuous_coe).isClosed
    have out : ∞ ∉ OnePoint.some '' Metric.closedBall (0:ℂ) R :=
      fun ⟨_,_,e⟩ => OnePoint.coe_ne_infty _ e
    apply continuousAt_snd.congr
    filter_upwards [(cl.isOpen_compl.preimage (continuous_snd (X := I))).mem_nhds
      (x := (t, (∞ : Y))) out] with p hp
    rcases p with ⟨s,w⟩
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hr : R ≤ ‖z‖ := by
        by_contra! ne
        exact hp ⟨z,Metric.mem_closedBall.mpr (by simpa using ne.le),rfl⟩
      exact congrArg OnePoint.some (scale_fix z hr).symm
  | coe z =>
    have emb := (Topology.IsOpenEmbedding.id (X := I)).prodMap
      (OnePoint.isOpenEmbedding_coe (X := ℂ))
    apply (emb.continuousAt_iff (x := (t,z))).mp
    change ContinuousAt (fun p : I × ℂ => (scale R (a p.1) p.2 : Y)) (t,z)
    apply OnePoint.continuous_coe.continuousAt.comp
    unfold scale
    exact ((show ContinuousAt (fun p : I × ℂ => den R (a p.1) p.2) (t,z) from by
      unfold den; fun_prop).inv₀ (den_pos (pos t) z).ne').smul continuousAt_snd

theorem scale_homeo (hR : 0 < R) (hb : 0 ≤ b) : IsHomeomorph (scaleY R b) := by
  have pos : 0 < 1 + b*R := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb hR.le)
  let c := -b / (1+b*R)
  have pc : 0 < 1 + c*R := by
    unfold c
    field_simp
    ring_nf
    exact one_pos
  have hc : c + b + b*c*R = 0 := by
    unfold c
    field_simp
    ring
  have hc' : b + c + c*b*R = 0 := by rw [add_comm b c, mul_comm c b]; exact hc
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨(scale_cont hR (continuous_const (y := b)) (fun _ => hb)).comp
      ((continuous_const (y := (0 : I))).prodMk continuous_id),
    (Function.LeftInverse.injective (scaleY_inv pos hc)),
      (Function.RightInverse.surjective (scaleY_inv pc hc'))⟩

/-- The radial adjustment is isotopic to the identity relative to all
marks outside the disk and the possible central mark. -/
theorem scale_iso (hR : 0 < R) (hb : 0 ≤ b) {P : Set Y}
    (bound : ∀ z : ℂ, (z:Y) ∈ P → z = 0 ∨ R ≤ ‖z‖) :
    ∃ u : Y ≃ₜ Y, SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl Y).toContinuousMap P ∧
      ∀ z, u z = scaleY R b z := by
  let u := (scale_homeo hR hb).homeomorph _
  let a : I → ℝ := fun t => (t:ℝ)*b
  have pos (t) : 0 ≤ a t := mul_nonneg t.property.1 hb
  let H : ContinuousMap.HomotopyRel (Homeomorph.refl Y).toContinuousMap u.toContinuousMap P :=
    { toFun := fun p => scaleY R (a p.1) p.2
      continuous_toFun := scale_cont hR (by unfold a; fun_prop) pos
      map_zero_left := by
        intro z
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z =>
          apply congrArg OnePoint.some
          change scale R (a 0) z = z
          simp [scale,den,a]
      map_one_left := by intro z; rw [show a 1 = b by simp [a]]; rfl
      prop' := by
        intro t z hz
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z =>
          change (scale R (a t) z : Y) = ↑z
          apply congrArg OnePoint.some
          rcases bound z hz with rfl | h
          · simp [scale]
          exact scale_fix z h }
  exact ⟨u,⟨H.symm,fun t => scale_homeo hR (pos (unitInterval.symm t))⟩,fun _ => rfl⟩


variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem bounded {E : Set Y} (c : IsCompact E) (n : ∞ ∉ E) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, (z:Y) ∈ E → ‖z‖ + 1 ≤ R := by
  have fin : E ⊆ south.source := by
    rw [south_source]
    exact fun x h e => n ((show x = ∞ from e) ▸ h)
  obtain ⟨r,hr⟩ := (c.image_of_continuousOn (south.continuousOn.mono fin)).isBounded.exists_norm_le
  refine ⟨max 0 r + 1, by positivity, ?_⟩
  intro z hz
  have iz : z ∈ south '' E := ⟨z,hz,south_coe _⟩
  exact add_le_add_left ((hr z iz).trans (le_max_right _ _)) _

/-- Near a single point there is no essential circle. In the chart with
that point at infinity, a compact connected disk contains all other marks. -/
theorem small_at (e : S ≃ₜ Y) {P : Set S} (fin : P.Finite) (x : S) :
    ∃ U : Set S, x ∈ U ∧ IsOpen U ∧ ∀ D, D ⊆ U → ¬ EssentialCurve P D := by
  obtain ⟨b,_,hb⟩ := send_to_infty (e x)
  let g := e.trans b
  have gx : g x = ∞ := hb
  have out : ∞ ∉ g '' (P \ {x}) := by
    rintro ⟨s,hs,h⟩
    exact hs.2 (g.injective (h.trans gx.symm))
  obtain ⟨R,hR,bound⟩ := bounded ((fin.sdiff.image g).isCompact) out
  let K := (g.symm ∘ OnePoint.some) '' Metric.closedBall (0:ℂ) R
  have cont := g.symm.continuous.comp OnePoint.continuous_coe
  have cl : IsClosed K := ((isCompact_closedBall _ _).image cont).isClosed
  have conn : IsPreconnected K :=
    (convex_closedBall (0:ℂ) R).isPreconnected.image _ cont.continuousOn
  have miss : x ∉ K := by
    rintro ⟨u,_,h⟩
    exact OnePoint.coe_ne_infty _ ((g.symm_apply_eq.mp h).trans gx)
  have covers (z : S) (hz : z ∈ P) (ne : z ≠ x) : z ∈ K := by
    have mem : g z ∈ g '' (P \ {x}) := mem_image_of_mem _ ⟨hz,ne⟩
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp
      (show g z ≠ ∞ from fun h => out (h ▸ mem))
    refine ⟨w,Metric.mem_closedBall.mpr ?_,g.symm_apply_eq.mpr hw⟩
    rw [dist_zero_right]
    linarith [bound w (hw.symm ▸ mem)]
  refine ⟨Kᶜ,miss,cl.isOpen_compl,?_⟩
  intro D sub hD
  obtain ⟨a,ha,b,hb,db⟩ := separation_of_sphere e P D hD.1 hD.2.1
  have hits (s : S) (hs : s ∉ D) : (connectedComponentIn Dᶜ s ∩ K).Nonempty := by
    obtain ⟨u,hu,v,hv,ne,us,vs⟩ := hD.2.2 s hs
    by_cases h : u = x
    · exact ⟨v,vs,covers v hv (fun a => ne (h.trans a.symm))⟩
    exact ⟨u,us,covers u hu h⟩
  obtain ⟨u,ua,uk⟩ := hits a ha
  obtain ⟨v,vb,vk⟩ := hits b hb
  have uv := conn.subset_connectedComponentIn uk
    (show K ⊆ Dᶜ from fun _ h d => sub d h) vk
  exact db (by rw [connectedComponentIn_eq ua, connectedComponentIn_eq uv, ← connectedComponentIn_eq vb]
               exact mem_connectedComponentIn hb)

/-- A small enough neighborhood of a value pulls back into disjoint
neighborhoods of the fiber, none of which contains an essential circle. -/
theorem small_fiber [ChartedSpace Plane S] [CompactSpace S] (F : ThurstonMap S) (y : S) :
    ∃ V ∈ 𝓝 y, ∀ D, MapsTo F.f D V → ¬ EssentialCurve F.P D := by
  choose U hu op good using small_at F.sphere.some F.pcf
  let K := F.f ⁻¹' {y}
  obtain ⟨W,hw,sep⟩ := (F.fiber_finite y).t2_separation
  let A (x : S) := W x ∩ U x
  have oa (x : S) : IsOpen (A x) := (hw x).2.inter (op x)
  let V := {z | F.f ⁻¹' {z} ⊆ ⋃ x ∈ K, A x}
  have hv : V ∈ 𝓝 y := by
    refine F.continuous.isClosedMap.eventually_nhds_fiber
      (p := fun z => z ∈ ⋃ x ∈ K, A x) y ?_
    intro x hx
    filter_upwards [(oa x).mem_nhds ⟨(hw x).1,hu x⟩] with z hz
    exact mem_biUnion hx hz
  refine ⟨V,hv,?_⟩
  intro D maps hd
  have conn : IsPreconnected D := by
    let := hd.1.some.symm.pathConnectedSpace
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have sub : D ⊆ ⋃ x ∈ K, A x := fun z hz => (maps hz) (show z ∈ F.f ⁻¹' {F.f z} from rfl)
  obtain ⟨z,hz⟩ : D.Nonempty := ⟨_,(hd.1.some.symm 1).property⟩
  obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp (sub hz)
  apply good x D _ hd
  refine (conn.subset_left_of_subset_union (oa x)
    (isOpen_biUnion (s := K \ {x}) (fun i _ => oa i)) ?_ ?_ ⟨z,hz,hzx⟩).trans inter_subset_right
  · apply Set.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨k,hk,hkw⟩ := mem_iUnion₂.mp hw'
    exact Set.disjoint_left.mp (sep hx hk.1 (Ne.symm hk.2)) hw.1 hkw.1
  · intro w hw
    obtain ⟨k,hk,hkw⟩ := mem_iUnion₂.mp (sub hw)
    by_cases eq : k = x
    · exact Or.inl (eq ▸ hkw)
    exact Or.inr (mem_biUnion (show k ∈ K \ {x} from ⟨hk,eq⟩) hkw)


variable {P E : Set S}

omit [T2Space S] in
/-- Put one side at infinity, fix the center, and move the other marks
strictly outside a disk containing the entire curve. -/
theorem coordinates (e : S ≃ₜ Y) (fp : P.Finite)
    (h : Nonempty (E ≃ₜ Circle)) (dis : Disjoint E P)
    {x : S} (hx : x ∈ Eᶜ) (thin : (P ∩ connectedComponentIn Eᶜ x).Subsingleton) :
    ∃ (g : S ≃ₜ Y) (R : ℝ), 0 < R ∧
      (∀ z : ℂ, (z:Y) ∈ g '' P → z = 0 ∨ R ≤ ‖z‖) ∧ ∞ ∉ g '' E ∧
      ∀ z : ℂ, (z:Y) ∈ g '' E → ‖z‖ + 1 ≤ R := by
  obtain ⟨a,ha,b,hb,ne⟩ := separation_of_sphere e P E h dis
  let U := connectedComponentIn Eᶜ x
  obtain ⟨y,hy,ny⟩ : ∃ y ∈ Eᶜ, y ∉ U := by
    by_cases k : a ∈ U
    · exact ⟨b,hb,fun l => ne (by rw [← connectedComponentIn_eq k]; exact l)⟩
    exact ⟨a,ha,k⟩
  obtain ⟨p,hp,only⟩ : ∃ p ∈ U, ∀ z ∈ P, z ∈ U → z = p := by
    by_cases h : (P ∩ U).Nonempty
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,hp.2,fun _ h k => thin ⟨h,k⟩ hp⟩
    exact ⟨x,mem_connectedComponentIn hx,fun _ h' k => (h ⟨_,h',k⟩).elim⟩
  obtain ⟨t,_,top⟩ := send_to_infty (e y)
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp
    (show t (e p) ≠ ∞ from fun he => ny ((e.injective (t.injective (he.trans top.symm))) ▸ hp))
  let g := e.trans (t.trans (Homeomorph.addRight (-w)).onePointCongr)
  have gy : g y = ∞ := by
    change (Homeomorph.addRight (-w)).onePointCongr (t (e y)) = _
    rw [top]
    rfl
  have gp : g p = ((0 : ℂ) : Y) := by
    change (Homeomorph.addRight (-w)).onePointCongr (t (e p)) = _
    rw [← hw]
    exact congrArg OnePoint.some (add_neg_cancel w)
  let A := g '' E
  have ha : Nonempty (A ≃ₜ Circle) := ⟨(g.image E).symm.trans h.some⟩
  have hu : g '' U = Pants.side A (g x) := by
    rw [show U = _ from rfl, g.image_connectedComponentIn hx, g.image_compl]
  have miss (z : S) (hz : z ∈ Eᶜ) : g z ∈ Aᶜ := fun a => hz (g.injective.mem_set_image.mp a)
  have ex : ∞ ∈ Aᶜ := gy ▸ miss y hy
  have nx : ∞ ∉ Pants.side A (g x) := by
    rw [← hu,← gy]
    exact mt g.injective.mem_set_image.mp ny
  let W := Pants.side A ∞
  have sub : g '' (P \ {p}) ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    refine Pants.two_of_circle ha (miss x hx) ex
      (miss z (Set.disjoint_right.mp dis hz.1)) nx ?_
    rw [← hu]
    exact fun h => hz.2 (only z hz.1 (g.injective.mem_set_image.mp h))
  have outside : g p ∉ W := by
    intro k
    have i : g p ∈ Pants.side A (g x) := hu ▸ mem_image_of_mem _ hp
    exact nx (by rw [Pants.same i k]; exact mem_connectedComponentIn ex)
  obtain ⟨R,hR,bo⟩ := bounded (Pants.closed_of_circle ha).isCompact ex
  let V := (OnePoint.some '' Metric.closedBall (0:ℂ) R)ᶜ
  have ov : IsOpen V := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hit : (W ∩ V).Nonempty :=
    ⟨∞,mem_connectedComponentIn ex,fun ⟨z,_,eq⟩ => OnePoint.coe_ne_infty z eq⟩
  obtain ⟨u,fix,send⟩ := Pants.squeeze (Pants.open_side_of_circle ha ∞)
    isPreconnected_connectedComponentIn outside ov hit (fp.sdiff.image g) sub
  have eq : (g.trans u) '' E = A := by
    apply Set.image_congr
    intro z hz
    exact fix (g z) (fun k => Pants.side_sub _ _ k (mem_image_of_mem _ hz))
  refine ⟨g.trans u,R,hR,?_,by rw [eq]; exact ex,by rw [eq]; exact bo⟩
  rintro z ⟨s,hs,hsz⟩
  by_cases hsp : s = p
  · apply Or.inl
    apply OnePoint.coe_injective
    exact hsz.symm.trans ((congrArg (g.trans u) hsp).trans ((fix _ outside).trans gp))
  right
  have mem := send (mem_image_of_mem g (show s ∈ P \ {p} from ⟨hs,hsp⟩))
  by_contra! h
  exact mem ⟨z,Metric.mem_closedBall.mpr (by simpa using h.le),hsz.symm⟩


omit [T2Space S] in
/-- Shrink the circle as far as desired by an ambient isotopy. -/
theorem shrink (e : S ≃ₜ Y) (fp : P.Finite)
    (h : Nonempty (E ≃ₜ Circle)) (dis : Disjoint E P)
    {x : S} (hx : x ∈ Eᶜ) (thin : (P ∩ connectedComponentIn Eᶜ x).Subsingleton) :
    ∃ p : S, ∀ V ∈ 𝓝 p, ∃ u : S ≃ₜ S,
      SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl S).toContinuousMap P ∧
      MapsTo u E V := by
  obtain ⟨g,R,hR,mark,miss,bound⟩ := coordinates e fp h dis hx thin
  refine ⟨g.symm (↑(0:ℂ)),?_⟩
  intro V hV
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp
    ((g.symm.continuous.comp OnePoint.continuous_coe).continuousAt.preimage_mem_nhds
      (x := (0:ℂ)) hV)
  let b := R / ε
  have hb : 0 ≤ b := (div_pos hR hε).le
  have pos := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb hR.le)
  obtain ⟨u,hu,eq⟩ := scale_iso hR hb mark
  let v := g.trans (u.trans g.symm)
  have iso := (hu.postcomp g.symm).precompMarking g.symm (show g.symm '' (g '' P) = P by rw [g.image_symm, preimage_image_eq _ g.injective])
  have id : (g.symm.toContinuousMap.comp (Homeomorph.refl Y).toContinuousMap).comp
      g.symm.symm.toContinuousMap = (Homeomorph.refl S).toContinuousMap := by
    ext x
    exact g.symm_apply_apply _
  rw [id] at iso
  refine ⟨v,iso,?_⟩
  intro z hz
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp
    (show g z ≠ ∞ from fun e => miss ⟨z,hz,e⟩)
  have norm := bound w ⟨z,hz,hw.symm⟩
  change g.symm (u (g z)) ∈ V
  rw [eq,← hw]
  refine sub (show scale R b w ∈ Metric.ball (0:ℂ) ε from ?_)
  rw [Metric.mem_ball,dist_zero_right,scale_norm pos, div_lt_iff₀ (den_pos pos w)]
  have est : 1 + b ≤ den R b w :=
    add_le_add_right (le_mul_of_one_le_right hb ((show 1 ≤ R - ‖w‖ by linarith).trans
      (le_max_right _ _))) _
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left est hε.le)
  rw [mul_add,mul_one,show ε * b = R by unfold b; field_simp]
  linarith

omit [T2Space S] in
/-- There is no essential lift of a peripheral or inessential circle. -/
theorem no_lift [ChartedSpace Plane S] (F : ThurstonMap S)
    (h : Nonempty (E ≃ₜ Circle)) (dis : Disjoint E F.P)
    {x : S} (hx : x ∈ Eᶜ) (thin : (F.P ∩ connectedComponentIn Eᶜ x).Subsingleton)
    {D : Set S} (hd : EssentialLift F E D) : False := by
  let e := F.sphere.some
  let := e.symm.t2Space
  let := e.symm.compactSpace
  obtain ⟨p,shrink⟩ := shrink e F.pcf h dis hx thin
  obtain ⟨V,hV,impossible⟩ := small_fiber F p
  obtain ⟨u,hu,maps⟩ := shrink V hV
  obtain ⟨v,hv,comm⟩ := F.liftsIsotopies u hu
  have fixed := hv.image_marking (show (Homeomorph.refl S) '' F.P = F.P by simp)
  refine impossible (v '' D) ?_ (hd.2.image v fixed)
  obtain ⟨z,_,rfl⟩ := hd.1
  rintro _ ⟨w,hw,rfl⟩
  rw [comm]
  exact maps (connectedComponentIn_subset (F.f ⁻¹' E) z hw)

end
end Surface.Peripheral
