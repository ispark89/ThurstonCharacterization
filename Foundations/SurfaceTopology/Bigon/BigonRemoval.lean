/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnularIsotopy

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Isotopy Surface.Curves
/-! # Empty bigon removal in a closed coordinate rectangle

The arcs in the rectangle are continuous graphs. We slide the first
graph below the second by a boundary-fixing isotopy of the entire
rectangle, extended by the identity. No differentiability or affine
shape of the arcs is required. The existence of such a rectangle for
a pair of intersecting curves is a separate issue.
-/
open Set Function Surface Thurston Topology
open scoped unitInterval
noncomputable section
namespace Surface.Bigon

/-- The multiplier sending a height to the other graph can be decreased
strictly at interior fibers while retaining multiplier one at each end. -/
private theorem choose_multiplier (a b : I → I) (ca : Continuous a) (cb : Continuous b)
    (ia : ∀ x, 0 < (a x : ℝ) ∧ (a x : ℝ) < 1)
    (ib : ∀ x, 0 < (b x : ℝ) ∧ (b x : ℝ) < 1)
    (l : (a 0 : ℝ) < (b 0 : ℝ)) (r : (a 1 : ℝ) < (b 1 : ℝ)) :
    ∃ c : I → ℝ, Continuous c ∧ (∀ x, 0 < c x) ∧ c 0 = 1 ∧ c 1 = 1 ∧
      ∀ x, c x * ((a x : ℝ) * (1 - (b x : ℝ))) < (b x : ℝ) * (1 - (a x : ℝ)) := by
  let d (x : I) : ℝ := (b x : ℝ) * (1 - (a x : ℝ)) / ((a x : ℝ) * (1 - (b x : ℝ)))
  let k (x : I) : ℝ := 1 - (x : ℝ) * (1 - (x : ℝ))
  let c (x : I) := min 1 (d x * k x)
  have dp (x : I) : 0 < (a x : ℝ) * (1 - (b x : ℝ)) :=
    mul_pos (ia x).1 (sub_pos.mpr (ib x).2)
  have pos (x : I) : 0 < d x :=
    div_pos (mul_pos (ib x).1 (sub_pos.mpr (ia x).2)) (dp x)
  have cd : Continuous d :=
    ((continuous_subtypeVal.comp cb).mul (continuous_const.sub (continuous_subtypeVal.comp ca))).div
      ((continuous_subtypeVal.comp ca).mul (continuous_const.sub (continuous_subtypeVal.comp cb)))
      (fun x => (dp x).ne')
  have ck : Continuous k :=
    continuous_const.sub (continuous_subtypeVal.mul (continuous_const.sub continuous_subtypeVal))
  have kp (x : I) : 0 < k x := by
    unfold k
    nlinarith [sq_nonneg ((x : ℝ) - 1/2)]
  have big (x : I) (h : (a x : ℝ) < (b x : ℝ)) : 1 < d x := by
    rw [show d x = _ from rfl, lt_div_iff₀ (dp x)]
    nlinarith
  have c0 : c 0 = 1 := by
    simpa [c,k] using (big 0 l).le
  have c1 : c 1 = 1 := by
    simpa [c,k] using (big 1 r).le
  refine ⟨c,continuous_const.min (cd.mul ck),fun x =>
    lt_min zero_lt_one (mul_pos (pos x) (kp x)),c0,c1,?_⟩
  intro x
  apply (lt_div_iff₀ (dp x)).mp
  change c x < d x
  by_cases hx : x = 0
  · rw [hx,c0]
    exact big 0 l
  by_cases hy : x = 1
  · rw [hy,c1]
    exact big 1 r
  have x0 : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 (fun e => hx (Subtype.ext e.symm))
  have x1 : (x : ℝ) < 1 := lt_of_le_of_ne x.property.2 (fun e => hy (Subtype.ext e))
  exact (min_le_right _ _).trans_lt (mul_lt_of_lt_one_right (pos x)
    (sub_lt_self _ (mul_pos x0 (sub_pos.mpr x1))))

/-- An isotopy of the rectangle, fixed on all four edges, moving the
first graph below the second when it starts below at the endpoints. -/
theorem rectangle_slide_below (a b : I → I) (ca : Continuous a) (cb : Continuous b)
    (ia : ∀ x, 0 < (a x : ℝ) ∧ (a x : ℝ) < 1)
    (ib : ∀ x, 0 < (b x : ℝ) ∧ (b x : ℝ) < 1)
    (l : (a 0 : ℝ) < (b 0 : ℝ)) (r : (a 1 : ℝ) < (b 1 : ℝ)) :
    ∃ H : ContinuousMap (I × (I × I)) (I × I), (∀ z, H (0,z) = z) ∧
      (∀ t : I, IsHomeomorph (fun z => H (t,z))) ∧
      (∀ (t : I) (z : I × I), z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 → H (t,z) = z) ∧
      ∀ x : I, (H (1,x,a x)).1 = x ∧ ((H (1,x,a x)).2 : ℝ) < (b x : ℝ) := by
  obtain ⟨c,cc,cp,c0,c1,lt⟩ := choose_multiplier a b ca cb ia ib l r
  let m (t x : I) : ℝ := 1 - (t : ℝ) + c x * (t : ℝ)
  have mp (t x : I) : 0 < m t x := intervalPush_den _ (cp x) t
  let K (t x y : I) : I := intervalPush (m t x) (mp t x) y
  let H (z : I × (I × I)) := (z.2.1, K z.1 z.2.1 z.2.2)
  have ch : Continuous H := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    apply Continuous.subtype_mk
    have ct : Continuous (fun z : I × (I × I) => (z.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    have cy : Continuous (fun z : I × (I × I) => (z.2.2 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
    have cm : Continuous (fun z : I × (I × I) => m z.1 z.2.1) :=
      (continuous_const.sub ct).add ((cc.comp (continuous_fst.comp continuous_snd)).mul ct)
    exact (cm.mul cy).div ((continuous_const.sub cy).add (cm.mul cy))
      (fun z => (intervalPush_den _ (mp z.1 z.2.1) z.2.2).ne')
  have kh (t x : I) : Bijective (K t x) := (intervalPush_homeomorph _ (mp t x)).bijective
  have home (t : I) : IsHomeomorph (fun z => H (t,z)) := by
    have bij : Bijective (fun z => H (t,z)) := by
      constructor
      · rintro ⟨x,y⟩ ⟨u,v⟩ heq
        change (x,K t x y) = (u,K t u v) at heq
        obtain ⟨rfl,h⟩ := Prod.mk.inj heq
        exact Prod.ext rfl ((kh t x).1 h)
      · rintro ⟨x,y⟩
        obtain ⟨z,h⟩ := (kh t x).2 y
        exact ⟨(x,z),Prod.ext rfl h⟩
    let e := Equiv.ofBijective _ bij
    have ce : Continuous e := ch.comp (continuous_const.prodMk continuous_id)
    exact ce.homeoOfEquivCompactToT2.isHomeomorph
  have same (t x y : I) (hm : m t x = 1) : K t x y = y := by
    apply Subtype.ext
    change m t x * (y : ℝ) / (1 - (y : ℝ) + m t x * (y : ℝ)) = (y : ℝ)
    rw [hm]
    ring_nf
  refine ⟨⟨H,ch⟩,fun z => Prod.ext rfl (same 0 z.1 z.2 (by simp [m])),home,?_,?_⟩
  · rintro t ⟨x,y⟩ h
    refine Prod.ext rfl (show K t x y = y from ?_)
    change x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 at h
    rcases h with rfl|rfl|rfl|rfl
    · exact same _ _ _ (by simp [m,c0])
    · exact same _ _ _ (by simp [m,c1])
    · apply Subtype.ext
      simp [K,intervalPush]
    · apply Subtype.ext
      simp [K,intervalPush,div_self (mp t x).ne']
  · intro x
    refine ⟨rfl,?_⟩
    change m 1 x * (a x : ℝ) / (1 - (a x : ℝ) + m 1 x * (a x : ℝ)) < (b x : ℝ)
    rw [div_lt_iff₀ (intervalPush_den _ (mp 1 x) _), show m 1 x = c x by simp [m]]
    linarith only [lt x]

variable {S : Type} [TopologicalSpace S]

/-- A closed rectangle containing just the indicated arcs of the two
curves. The region between the two meetings contains no marks. The
orientation of the vertical coordinate is chosen so that the moving
arc starts and ends below the fixed one. -/
structure BigonChart (P C D : Set S) where
  A : Set S
  e : I × I ≃ₜ A
  unmarked : Disjoint A P
  edge : ∀ x : A, x.val ∈ frontier A →
    (e.symm x).1 = 0 ∨ (e.symm x).1 = 1 ∨ (e.symm x).2 = 0 ∨ (e.symm x).2 = 1
  a : I → I
  b : I → I
  ca : Continuous a
  cb : Continuous b
  ia : ∀ x, 0 < (a x : ℝ) ∧ (a x : ℝ) < 1
  ib : ∀ x, 0 < (b x : ℝ) ∧ (b x : ℝ) < 1
  starts : (a 0 : ℝ) < (b 0 : ℝ)
  ends : (a 1 : ℝ) < (b 1 : ℝ)
  first : ∀ x y, (e (x,y)).val ∈ C ↔ y = a x
  second : ∀ x y, (e (x,y)).val ∈ D ↔ y = b x
  p : I
  q : I
  ordered : p < q
  meetings : ∀ x, a x = b x ↔ x = p ∨ x = q

namespace BigonChart
variable {P C D : Set S} (B : BigonChart P C D)

def left : S := (B.e (B.p,B.a B.p)).val
def right : S := (B.e (B.q,B.a B.q)).val

theorem distinct : B.left ≠ B.right := by
  intro h
  have h' : (B.p,B.a B.p) = (B.q,B.a B.q) := B.e.injective (Subtype.ext h)
  exact B.ordered.ne (congrArg Prod.fst h')

theorem crossings : (C ∩ D) ∩ B.A = {B.left,B.right} := by
  ext z
  constructor
  · rintro ⟨⟨hc,hd⟩,ha⟩
    obtain ⟨⟨x,y⟩,he⟩ := B.e.surjective ⟨z,ha⟩
    have hz : (B.e (x,y)).val = z := congrArg Subtype.val he
    rw [← hz] at hc hd ⊢
    obtain rfl := (B.first x y).mp hc
    rcases (B.meetings x).mp ((B.second x _).mp hd) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases h with h|h
    · rw [h]
      exact ⟨⟨(B.first _ _).mpr rfl,
        (B.second _ _).mpr ((B.meetings B.p).mpr (Or.inl rfl))⟩,(B.e _).property⟩
    · have heq : z = B.right := h
      rw [heq]
      exact ⟨⟨(B.first _ _).mpr rfl,
        (B.second _ _).mpr ((B.meetings B.q).mpr (Or.inr rfl))⟩,(B.e _).property⟩

variable [T2Space S] [CompactSpace S]

omit [CompactSpace S] in
/-- An ambient isotopy rel the marks, supported in the rectangle,
deletes exactly the two indicated intersections and creates none. -/
theorem remove_supported :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap
      u.toContinuousMap P ∧ (∀ x ∉ B.A, u x = x) ∧
      (u '' C) ∩ D = (C ∩ D) \ {B.left,B.right} := by
  obtain ⟨H,h0,home,fix,below⟩ := rectangle_slide_below B.a B.b B.ca B.cb B.ia B.ib
    B.starts B.ends
  let K (z : I × B.A) := B.e (H (z.1,B.e.symm z.2))
  have ck : Continuous K :=
    B.e.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (B.e.symm.continuous.comp continuous_snd)))
  have start (x : B.A) : K (0,x) = x := by
    simp only [K,h0,B.e.apply_symm_apply]
  have kh (t : I) : IsHomeomorph (fun x : B.A => K (t,x)) :=
    (B.e.symm.trans (((home t).homeomorph _).trans B.e)).isHomeomorph
  have edge (t : I) (x : B.A) (hx : x.val ∈ frontier B.A) : K (t,x) = x := by
    unfold K
    rw [fix t _ (B.edge x hx), B.e.apply_symm_apply]
  have cl : IsClosed B.A := (isCompact_iff_compactSpace.mpr B.e.compactSpace).isClosed
  obtain ⟨u,iso,onA,off⟩ := extend_supported_isotopy cl B.unmarked ⟨K,ck⟩ start kh edge
  have avoids (z : S) (hz : z ∈ B.A) (hc : z ∈ C) : u z ∉ D := by
    obtain ⟨⟨x,y⟩,he⟩ := B.e.surjective ⟨z,hz⟩
    have hval : (B.e (x,y)).val = z := congrArg Subtype.val he
    rw [← hval] at hc ⊢
    obtain rfl := (B.first x y).mp hc
    rw [onA (B.e (x,B.a x))]
    change (B.e (H (1,B.e.symm (B.e (x,B.a x))))).val ∉ D
    rw [B.e.symm_apply_apply]
    intro hd
    have bad := (B.second _ _).mp hd
    have bad2 := bad.trans (congrArg B.b (below x).1)
    exact (below x).2.ne (congrArg Subtype.val bad2)
  refine ⟨u,iso,off,?_⟩
  rw [← B.crossings]
  ext z
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,hd⟩
    have h : w ∉ B.A := fun ha => avoids w ha hw hd
    rw [off w h] at hd ⊢
    exact ⟨⟨hw,hd⟩,fun hm => h hm.2⟩
  · rintro ⟨hc,hout⟩
    have h : z ∉ B.A := fun ha => hout ⟨hc,ha⟩
    exact ⟨⟨z,hc.1,off z h⟩,hc.2⟩

omit [CompactSpace S] in
theorem remove :
    ∃ C', CurveIsotopic P C C' ∧ C' ∩ D = (C ∩ D) \ {B.left,B.right} := by
  obtain ⟨u,iso,_,he⟩ := B.remove_supported
  exact ⟨_,⟨u,iso,rfl⟩,he⟩

include B in
omit [CompactSpace S] in
theorem decrease (fin : (C ∩ D).Finite) :
    ∃ C', CurveIsotopic P C C' ∧ (C' ∩ D).Finite ∧ (C' ∩ D).ncard + 2 = (C ∩ D).ncard := by
  obtain ⟨C',iso,he⟩ := B.remove
  have sub : {B.left,B.right} ⊆ C ∩ D := by rw [← B.crossings]; exact inter_subset_left
  refine ⟨C',iso,?_,?_⟩
  · rw [he]
    exact fin.sdiff
  · rw [he,← ncard_pair B.distinct]
    exact ncard_sdiff_add_ncard_of_subset sub fin

end BigonChart

variable [T2Space S] [CompactSpace S] {P C D : Set S}

omit [CompactSpace S] in
/-- Iterate empty-bigon removal. The only geometric input is the
existence of a chart whenever the current representative still meets
the fixed curve. Finiteness is needed just at the start. -/
theorem remove_bigons (fin : (C ∩ D).Finite)
    (find : ∀ C', CurveIsotopic P C C' → (C' ∩ D).Finite →
      (C' ∩ D).Nonempty → Nonempty (BigonChart P C' D)) :
    ∃ C', CurveIsotopic P C C' ∧ Disjoint C' D := by
  suffices step : ∀ n : ℕ, ∀ E, CurveIsotopic P C E → (E ∩ D).Finite → (E ∩ D).ncard ≤ n →
      ∃ C', CurveIsotopic P C C' ∧ Disjoint C' D from
    step _ C (CurveIsotopic.refl _ _) fin le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E iso f bnd
    by_cases ne : (E ∩ D).Nonempty
    · obtain ⟨B⟩ := find E iso f ne
      obtain ⟨E',iso',f',dec⟩ := B.decrease f
      exact ih (E' ∩ D).ncard (by omega) E' (iso.trans iso') f' le_rfl
    · exact ⟨E,iso,disjoint_left.mpr (fun x hx hd => ne ⟨x,hx,hd⟩)⟩

/-- Topological transversality. In a neighborhood of every meeting
the two curves are the coordinate axes of a local chart. Only the
germs enter this condition, so a modification supported away from
the remaining intersections preserves it. -/
def CrossesLocally (C D : Set S) : Prop :=
  ∀ x ∈ C ∩ D, ∃ e : OpenPartialHomeomorph S (ℝ × ℝ), x ∈ e.source ∧
    e x = (0,0) ∧ (∀ᶠ y in 𝓝 x, y ∈ C ↔ (e y).2 = 0) ∧
      (∀ᶠ y in 𝓝 x, y ∈ D ↔ (e y).1 = 0)

omit [CompactSpace S] in
/-- The supported isotopy leaves the germs at all surviving
intersections intact. No new transversality assumption is needed
after the first step. -/
theorem BigonChart.remove_crossing (B : BigonChart P C D) (reg : CrossesLocally C D) :
    ∃ C', CurveIsotopic P C C' ∧ CrossesLocally C' D ∧
      C' ∩ D = (C ∩ D) \ {B.left,B.right} := by
  obtain ⟨u,iso,off,he⟩ := B.remove_supported
  refine ⟨_,⟨u,iso,rfl⟩,?_,he⟩
  intro x hx
  rw [he,← B.crossings] at hx
  have cl : IsClosed B.A := (isCompact_iff_compactSpace.mpr B.e.compactSpace).isClosed
  have out : x ∈ B.Aᶜ := fun h => hx.2 ⟨hx.1,h⟩
  obtain ⟨e,src,center,hc,hd⟩ := reg x hx.1
  refine ⟨e,src,center,?_,hd⟩
  filter_upwards [cl.isOpen_compl.mem_nhds out,hc] with y hy hcy
  exact (show y ∈ u '' C ↔ y ∈ C by
    conv_lhs => rhs; rw [← off y hy]
    exact u.injective.mem_set_image).trans hcy

omit [CompactSpace S] in
/-- Finite iteration restricted to transverse representatives. One
only needs to locate a chart for pairs still in transverse position,
not at isolated tangencies. -/
theorem remove_crossing_bigons (fin : (C ∩ D).Finite) (reg : CrossesLocally C D)
    (find : ∀ C', CurveIsotopic P C C' → (C' ∩ D).Finite → CrossesLocally C' D →
      (C' ∩ D).Nonempty → Nonempty (BigonChart P C' D)) :
    ∃ C', CurveIsotopic P C C' ∧ Disjoint C' D := by
  suffices step : ∀ n : ℕ, ∀ E, CurveIsotopic P C E → (E ∩ D).Finite → CrossesLocally E D →
      (E ∩ D).ncard ≤ n → ∃ C', CurveIsotopic P C C' ∧ Disjoint C' D from
    step _ C (CurveIsotopic.refl _ _) fin reg le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E iso f cross bnd
    by_cases ne : (E ∩ D).Nonempty
    · obtain ⟨B⟩ := find E iso f cross ne
      obtain ⟨E',iso',cross',he⟩ := B.remove_crossing cross
      have sub : {B.left,B.right} ⊆ E ∩ D := by rw [← B.crossings]; exact inter_subset_left
      have dec := ncard_sdiff_add_ncard_of_subset sub f
      rw [ncard_pair B.distinct,← he] at dec
      have f' : (E' ∩ D).Finite := by rw [he]; exact f.sdiff
      exact ih (E' ∩ D).ncard (by omega) E' (iso.trans iso') f' cross' le_rfl
    · exact ⟨E,iso,disjoint_left.mpr (fun x hx hd => ne ⟨x,hx,hd⟩)⟩

end Surface.Bigon
end
