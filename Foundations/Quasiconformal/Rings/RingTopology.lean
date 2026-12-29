/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.RingRound
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
open Surface Surface.FiniteType
/-! # Separation by a horizontal circle of an image cylinder

A height coordinate on the annulus is continuous and open. A closed
band containing one complete level set has boundary circles on opposite
sides of that level. The closed region cut off towards the centre gives
a maximum principle for distance from a point of the level circle.
-/

open Set Filter Topology Complex Metric
noncomputable section
namespace Quasiconformal.Rings
namespace RingSeparation

variable (B : Cylinder (∅ : Set ℂ))

private def level (w : ℂ) : ℝ := (Function.invFunOn B.g (strip B.h) w).im

private theorem level_apply {z : ℂ} (hz : z ∈ strip B.h) : level B (B.g z) = z.im := by
  obtain ⟨h,e⟩ := Function.invFunOn_pos (show ∃ u ∈ strip B.h, B.g u = B.g z from ⟨z,hz,rfl⟩)
  obtain ⟨n,hn⟩ := (B.embedded _ h _ hz).mp e
  simp [level,hn]

private theorem level_continuous : ContinuousOn (level B) B.region := by
  rintro _ ⟨z,hz,rfl⟩
  apply ContinuousAt.continuousWithinAt
  apply tendsto_def.mpr
  intro s hs
  rw [level_apply B hz] at hs
  obtain ⟨U,inc,ou,zu⟩ := _root_.mem_nhds_iff.mp hs
  have op : IsOpen (strip B.h) := isOpen_lt continuous_im.abs continuous_const
  have im := B.open_image (op.inter (ou.preimage continuous_im)) inter_subset_left
  apply mem_of_superset (im.mem_nhds (mem_image_of_mem B.g (show z ∈ _ from ⟨hz,zu⟩)))
  rintro _ ⟨w,⟨hw,h⟩,rfl⟩
  change level B (B.g w) ∈ s
  exact (level_apply B hw).symm ▸ (show w.im ∈ s from inc h)

private theorem level_open {U : Set ℂ} (ou : IsOpen U) (sub : U ⊆ B.region) :
    IsOpen (level B '' U) := by
  have op : IsOpen (strip B.h) := isOpen_lt continuous_im.abs continuous_const
  let V := strip B.h ∩ B.g ⁻¹' U
  have ov : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (op.mem_nhds hz.1) ((B.hol.continuousOn.continuousAt
      (op.mem_nhds hz.1)).preimage_mem_nhds (ou.mem_nhds hz.2))
  have e : level B '' U = im '' V := by
    ext t
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨z,hz,rfl⟩ := sub hw
      exact ⟨z,⟨hz,hw⟩,(level_apply B hz).symm⟩
    · rintro ⟨z,⟨hz,h⟩,rfl⟩
      exact ⟨_,h,level_apply B hz⟩
  rw [e]
  exact isOpenMap_im _ ov

private def loop (t : ℝ) : Set ℂ := range (fun a : ℝ => B.g (a + t * I))

private theorem level_iff {t : ℝ} (ht : |t| < B.h/2) {w : ℂ} :
    w ∈ loop B t ↔ w ∈ B.region ∧ level B w = t := by
  constructor
  · rintro ⟨a,rfl⟩
    have haz : (a:ℂ) + t * I ∈ strip B.h := by simp [strip,ht]
    exact ⟨⟨_,haz,rfl⟩,(level_apply B haz).trans (by simp)⟩
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    rw [level_apply B hz] at h
    exact ⟨z.re,by simp [← h]⟩

private theorem loop_compact {t : ℝ} (ht : |t| < B.h/2) : IsCompact (loop B t) := by
  let p (a : ℝ) : ℂ := a + t * I
  have hp (a : ℝ) : p a ∈ strip B.h := by simp [p,strip,ht]
  have g : Continuous (B.g ∘ p) :=
    B.hol.continuousOn.comp_continuous (by unfold p; fun_prop) hp
  have eq : loop B t = (B.g ∘ p) '' Icc (0:ℝ) B.c := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨a,rfl⟩
    let u := a / B.c
    let b := Int.fract u * B.c
    have cp := B.cpos
    have b0 : 0 ≤ b := mul_nonneg (Int.fract_nonneg _) cp.le
    have b1 : b ≤ B.c := mul_le_of_le_one_left cp.le (Int.fract_lt_one _).le
    refine ⟨b,⟨b0,b1⟩,Eq.symm ((B.embedded _ (hp a) _ (hp b)).mpr ⟨⌊u⌋,?_⟩)⟩
    have e : b + (⌊u⌋:ℝ) * B.c = a := by
      unfold b
      rw [← add_mul, Int.fract_add_floor]
      exact div_mul_cancel₀ _ cp.ne'
    have he := congrArg (fun x : ℝ => (x:ℂ)) e
    push_cast at he
    unfold p
    rw [add_right_comm (b:ℂ),he]
  rw [eq]
  exact isCompact_Icc.image g

private def band (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | a ≤ dist z x ∧ dist z x ≤ b}

private def annulus (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | a < dist z x ∧ dist z x < b}

variable {x : ℂ} {a b : ℝ} {H : ℂ → ℝ}

private theorem compact_band : IsCompact (band x a b) :=
  (isCompact_closedBall x b).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    (fun _ h => h.2)

private theorem open_annulus : IsOpen (annulus x a b) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

private theorem annulus_sub : annulus x a b ⊆ band x a b :=
  fun _ h => ⟨h.1.le,h.2.le⟩

private theorem sign_sphere (hab : a < b) (ch : ContinuousOn H (band x a b))
    (nz : ∀ z ∈ band x a b, H z = 0 → z ∈ annulus x a b)
    {c : ℝ} (side : c = a ∨ c = b) {p : ℂ} (hp : p ∈ sphere x c)
    (pp : H p ≤ 0) : ∀ z ∈ sphere x c, H z < 0 := by
  have sb : sphere x c ⊆ band x a b := by
    intro z hz
    change a ≤ dist z x ∧ dist z x ≤ b
    rw [mem_sphere.mp hz]
    rcases side with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  intro z hz
  by_contra! hh
  have pre := isPreconnected_sphere (E := ℂ) (by simp) x c
  obtain ⟨w,hw,h⟩ := pre.intermediate_value hp hz (ch.mono sb) (show (0:ℝ) ∈ Icc _ _ from ⟨pp,hh⟩)
  obtain ⟨l,u⟩ := nz _ (sb hw) h
  rw [mem_sphere] at hw
  rcases side with rfl|rfl <;> linarith

private theorem orient (hab : a < b) (bp : 0 < b)
    (ch : ContinuousOn H (band x a b)) (oh : IsOpen (H '' annulus x a b))
    (nz : ∀ z ∈ band x a b, H z = 0 → z ∈ annulus x a b)
    (here : ∃ z ∈ band x a b, H z = 0) :
    ∃ J : ℂ → ℝ, ContinuousOn J (band x a b) ∧
      (∀ z, J z = 0 → H z = 0) ∧
      (∀ z ∈ sphere x a, J z < 0) ∧ (∀ z ∈ sphere x b, 0 < J z) := by
  let p := (b:ℂ) + x
  have hp : p ∈ sphere x b := by
    rw [mem_sphere, dist_add_self_left, Complex.norm_real, Real.norm_of_nonneg bp.le]
  obtain ⟨J,cj,oj,e,outer⟩ : ∃ J : ℂ → ℝ, ContinuousOn J (band x a b) ∧
      IsOpen (J '' annulus x a b) ∧
      (∀ z, J z = 0 ↔ H z = 0) ∧ (∀ z ∈ sphere x b, 0 < J z) := by
    rcases le_total (H p) 0 with h|h
    · refine ⟨fun z => -H z,ch.neg,?_,fun _ => neg_eq_zero,?_⟩
      · rw [show (fun z => -H z) = (Homeomorph.neg ℝ) ∘ H from rfl,image_comp]
        exact (Homeomorph.neg ℝ).isOpenMap _ oh
      · exact fun z hz => neg_pos.mpr (sign_sphere hab ch nz (Or.inr rfl) hp h z hz)
    · refine ⟨H,ch,oh,fun _ => Iff.rfl,?_⟩
      have m := sign_sphere hab ch.neg (fun z hz e => nz z hz (neg_eq_zero.mp e))
        (Or.inr rfl) hp (neg_nonpos.mpr h)
      exact fun z hz => neg_neg_iff_pos.mp (m z hz)
  refine ⟨J,cj,fun z => (e z).mp,?_,outer⟩
  obtain ⟨w,hw,he⟩ := here
  obtain ⟨z,hz,hm⟩ := compact_band.exists_isMinOn ⟨w,hw⟩ cj
  have small : J z ≤ 0 := (show J z ≤ J w from hm hw).trans_eq ((e w).mpr he)
  have lt : dist z x < b := hz.2.lt_of_ne (fun eq => (outer z (mem_sphere.mpr eq)).not_ge small)
  have za : z ∈ sphere x a := by
    rw [mem_sphere]
    apply le_antisymm _ hz.1
    by_contra! h
    have hmem := oj.mem_nhds (mem_image_of_mem J (show z ∈ annulus x a b from ⟨h,lt⟩))
    obtain ⟨u,d,⟨v,hv,rfl⟩⟩ := ((frequently_lt_nhds (J z)).and_eventually
      (eventually_mem_set.mpr hmem)).exists
    exact d.not_ge (hm (annulus_sub hv))
  exact sign_sphere hab cj (fun u hu h => nz u hu ((e u).mp h)) (Or.inl rfl) za small


private theorem band_around_level {l h : ℝ}
    (ne : {z ∈ annulus x l h | H z = 0}.Nonempty)
    (co : IsCompact {z ∈ annulus x l h | H z = 0}) :
    ∃ a b : ℝ, l < a ∧ a < b ∧ b < h ∧
      (∀ z ∈ band x a b, H z = 0 → z ∈ annulus x a b) ∧
      ∃ z ∈ band x a b, H z = 0 := by
  have dc : Continuous (fun z : ℂ => dist z x) := continuous_id.dist continuous_const
  obtain ⟨p,hp,mn⟩ := co.exists_isMinOn ne dc.continuousOn
  obtain ⟨q,hq,mx⟩ := co.exists_isMaxOn ne dc.continuousOn
  obtain ⟨a,la,ap⟩ := exists_between hp.1.1
  obtain ⟨b,qb,bh⟩ := exists_between hq.1.2
  have pq : dist p x ≤ dist q x := mn hq
  have ab := ap.trans (pq.trans_lt qb)
  refine ⟨a,b,la,ab,bh,?_,p,⟨ap.le,pq.trans qb.le⟩,hp.2⟩
  intro z hz e
  have hm : z ∈ {w ∈ annulus x l h | H w = 0} :=
    ⟨⟨la.trans_le hz.1,hz.2.trans_lt bh⟩,e⟩
  exact ⟨ap.trans_le (mn hm),(show dist z x ≤ dist q x from mx hm).trans_lt qb⟩

private theorem in_cut {J : ℂ → ℝ} {u : ℂ} (hab : a < b)
    (cj : ContinuousOn J (band x a b)) (inner : ∀ z ∈ sphere x a, J z < 0)
    (outer : ∀ z ∈ sphere x b, 0 < J z)
    (hu : u ∈ closedBall x a ∪ {z ∈ band x a b | J z ≤ 0})
    (no : ¬ (u ∈ band x a b ∧ J u = 0)) :
    closedBall x a ∪ {z ∈ band x a b | J z ≤ 0} ∈ 𝓝 u := by
  rcases lt_or_ge (dist u x) a with l|l
  · exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr l))
      (ball_subset_closedBall.trans subset_union_left)
  have h : u ∈ band x a b ∧ J u ≤ 0 := by
    rcases hu with h|h
    · have e := le_antisymm (mem_closedBall.mp h) l
      exact ⟨⟨l,e.le.trans hab.le⟩,(inner u (mem_sphere.mpr e)).le⟩
    · exact h
  have inB := h.1
  have lt : J u < 0 := h.2.lt_of_ne (fun e => no ⟨inB,e⟩)
  have lt' : dist u x < b := inB.2.lt_of_ne (fun e =>
    lt.not_ge (outer u (mem_sphere.mpr e)).le)
  have low : ∀ᶠ z in 𝓝[band x a b] u, J z < 0 :=
    Filter.Tendsto.eventually (cj u inB) (gt_mem_nhds lt)
  have e := eventually_nhdsWithin_iff.mp low
  filter_upwards [e,isOpen_ball.eventually_mem (mem_ball.mpr lt')] with z hz h'
  rcases le_total (dist z x) a with za|az
  · exact Or.inl za
  · exact Or.inr ⟨⟨az,(mem_ball.mp h').le⟩,(hz ⟨az,(mem_ball.mp h').le⟩).le⟩

/-- The image of every point inside the inner circle is at most
as far from a fixed point as the image of some point on the chosen level. -/
private theorem cut_max {f : ℂ → ℂ} (hab : a < b) (J : ℂ → ℝ)
    (cj : ContinuousOn J (band x a b)) (inner : ∀ z ∈ sphere x a, J z < 0)
    (outer : ∀ z ∈ sphere x b, 0 < J z)
    (cf : ContinuousOn f (closedBall x b))
    (of' : ∀ U : Set ℂ, IsOpen U → U ⊆ closedBall x b → IsOpen (f '' U))
    (w : ℂ) (ap : 0 < a) :
    ∃ z ∈ band x a b, J z = 0 ∧ ∀ y ∈ closedBall x a, dist (f y) w ≤ dist (f z) w := by
  let s := closedBall x a ∪ {z ∈ band x a b | J z ≤ 0}
  have cs : IsCompact s := (isCompact_closedBall _ _).union
    (compact_band.of_isClosed_subset (compact_band.isClosed.isClosed_le cj continuousOn_const)
      (fun _ h => h.1))
  have sub : s ⊆ closedBall x b := union_subset
    (closedBall_subset_closedBall hab.le) (fun _ h => h.1.2)
  obtain ⟨z,hz,hm⟩ := cs.exists_isMaxOn ⟨x,Or.inl (mem_closedBall_self ap.le)⟩
    (continuous_dist.comp_continuousOn ((cf.mono sub).prodMk (continuousOn_const (c := w))))
  have key : z ∈ band x a b ∧ J z = 0 := by
    by_contra h
    have hi := in_cut hab cj inner outer hz h
    obtain ⟨V,v,vo,zv⟩ := _root_.mem_nhds_iff.mp hi
    have sub' : f '' V ⊆ closedBall w (dist (f z) w) := by
      rintro _ ⟨y,hy,rfl⟩
      exact hm (v hy)
    have bad := interior_maximal sub' (of' V vo (v.trans sub)) (mem_image_of_mem f zv)
    rw [interior_closedBall',mem_ball] at bad
    exact bad.false
  exact ⟨z,key.1,key.2,fun y hy => hm (Or.inl hy)⟩

end RingSeparation

open RingSeparation

/-- Each horizontal circle in the image cylinder has diameter at least
half the distance between images of any two points inside the inner circle. -/
theorem RingOn.loop_span_post (g : ℂ ≃ₜ ℂ) {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ} (q : RingOn K D f)
    (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D) {x y : ℂ} {l R : ℝ}
    (hl : 0 < l) (sub : Metric.closedBall x R ⊆ D) (hy : dist y x ≤ l)
    (B : Cylinder (∅ : Set ℂ))
    (e : B.region = f '' {z : ℂ | l < dist z x ∧ dist z x < R})
    (t : ℝ) (ht : |t| < B.h/2) :
    ∃ a b : ℝ, dist (g (f y)) (g (f x)) ≤ 2 * dist (g (B.g (a + t * I))) (g (B.g (b + t * I))) := by
  let E := annulus x (l) (R)
  let H : ℂ → ℝ := fun z => level B (f z) - t
  let w := B.g (((0:ℝ):ℂ) + t * I)
  have wm : w ∈ loop B t := ⟨0,rfl⟩
  have small : E ⊆ closedBall x (R) := fun _ h => h.2.le
  have ed := small.trans sub
  have maps : MapsTo f E B.region := by rw [e]; exact mapsTo_image f E
  have ch : ContinuousOn H E :=
    ((level_continuous B).comp (cf.mono ed) maps).sub (continuousOn_const (c := t))
  have eq : {z ∈ E | H z = 0} = closedBall x (R) ∩ f ⁻¹' loop B t := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨small hz,(level_iff B ht).mpr ⟨maps hz,sub_eq_zero.mp h⟩⟩
    · rintro ⟨hz,h⟩
      obtain ⟨inB,eq⟩ := (level_iff B ht).mp h
      rw [e] at inB
      obtain ⟨u,hu,he⟩ := inB
      exact ⟨(inj (ed hu) (sub hz) he) ▸ (show u ∈ E from hu),sub_eq_zero.mpr eq⟩
  have ne : {z ∈ E | H z = 0}.Nonempty := by
    have inB := ((level_iff B ht).mp wm).1
    rw [e] at inB
    obtain ⟨z,hz,he⟩ := inB
    exact ⟨z,hz,sub_eq_zero.mpr (he.symm ▸ ((level_iff B ht).mp wm).2)⟩
  have co : IsCompact {z ∈ E | H z = 0} := by
    rw [eq]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      ((cf.mono sub).preimage_isClosed_of_isClosed isClosed_closedBall
        (loop_compact B ht).isClosed) inter_subset_left
  obtain ⟨a,b,la,ab,bh,nz,here⟩ := band_around_level ne co
  have be : band x a b ⊆ E := fun _ h => ⟨la.trans_le h.1,h.2.trans_lt bh⟩
  have oh : IsOpen (H '' annulus x a b) := by
    have inn := (annulus_sub.trans be)
    have fo := q.open_image op open_annulus (inn.trans ed)
    have lo := level_open B fo (image_subset_iff.mpr (maps.mono_left inn))
    rw [show H = (fun u : ℝ => u-t) ∘ level B ∘ f from rfl,image_comp,image_comp]
    exact isOpenMap_sub_right t _ lo
  have ap : 0 < a := hl.trans la
  obtain ⟨J,cj,eJ,inner,outer⟩ := orient ab (ap.trans ab) (ch.mono be) oh nz here
  have bd := (closedBall_subset_closedBall bh.le).trans sub
  obtain ⟨z,hz,zj,hm⟩ := cut_max ab J cj inner outer (g.continuous.comp_continuousOn (cf.mono bd))
    (fun U ou inc => by rw [image_comp]; exact g.isOpenMap _ (q.open_image op ou (inc.trans bd))) (g w) ap
  have m : f z ∈ loop B t :=
    (level_iff B ht).mpr ⟨maps (be hz),sub_eq_zero.mp (eJ z zj)⟩
  obtain ⟨u,hu⟩ := m
  refine ⟨u,0,?_⟩
  change B.g (u + t*I) = f z at hu
  rw [hu]
  change dist (g (f y)) (g (f x)) ≤ 2 * dist (g (f z)) (g w)
  have m1 := hm x (mem_closedBall_self ap.le)
  have m2 := hm y (mem_closedBall.mpr (hy.trans la.le))
  simp only [Function.comp_apply] at m1 m2
  linarith [dist_triangle_right (g (f y)) (g (f x)) (g w)]

/-- Each horizontal circle in the image cylinder has diameter at least
half the distance between images of any two points inside the inner circle. -/
theorem RingOn.loop_span_between {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ} (q : RingOn K D f)
    (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D) {x y : ℂ} {l R : ℝ}
    (hl : 0 < l) (sub : Metric.closedBall x R ⊆ D) (hy : dist y x ≤ l)
    (B : Cylinder (∅ : Set ℂ))
    (e : B.region = f '' {z : ℂ | l < dist z x ∧ dist z x < R})
    (t : ℝ) (ht : |t| < B.h/2) :
    ∃ a b : ℝ, dist (f y) (f x) ≤ 2 * dist (B.g (a + t * I)) (B.g (b + t * I)) :=
  q.loop_span_post (Homeomorph.refl ℂ) op cf inj hl sub hy B e t ht

/-- The previous fixed-ratio version. -/
theorem RingOn.loop_span {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ} (q : RingOn K D f)
    (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D) {x y : ℂ} {r : ℝ}
    (hr : 0 < r) (sub : Metric.closedBall x (4*r) ⊆ D) (hy : dist y x ≤ r)
    (B : Cylinder (∅ : Set ℂ))
    (e : B.region = f '' {z : ℂ | 2*r < dist z x ∧ dist z x < 4*r})
    (t : ℝ) (ht : |t| < B.h/2) :
    ∃ a b : ℝ, dist (f y) (f x) ≤ 2 * dist (B.g (a + t * I)) (B.g (b + t * I)) :=
  q.loop_span_between op cf inj (by positivity) sub (hy.trans (by linarith)) B e t ht

end Quasiconformal.Rings
end
