/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexOrientation
public import Foundations.SurfaceTopology.Disk.DiskCrosscut
public import Foundations.SurfaceTopology.Disk.ConvexCells
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
/-! # Extending an embedded ribbon

A partial planar homeomorphism along the horizontal unit interval
is assumed to fix the ends as germs and to respect the open box.
Correct the two long sides of a narrow rectangle by crosscut exchange.
Once the boundary is fixed, the middle rectangle can be replaced by
the original map. This retains germs along the whole interval. -/
open Set Function Filter Topology Metric Surface Surface.Disk
open scoped unitInterval
noncomputable section
namespace Teichmuller.Gardiner
namespace Ribbon

private def pt (x y : ℝ) : ℂ := ⟨x,y⟩

private theorem pt_cont {T : Type} [TopologicalSpace T] {x y : T → ℝ}
    (cx : Continuous x) (cy : Continuous y) : Continuous (fun t => pt (x t) (y t)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (cx.prodMk cy)

private def box (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d

private theorem inside {a b c d : ℝ} {w : ℂ} :
    w ∈ interior (box a b c d) ↔ w.re ∈ Ioo a b ∧ w.im ∈ Ioo c d := by
  rw [box,Complex.interior_reProdIm,interior_Icc,interior_Icc,Complex.mem_reProdIm]

private theorem box_cell {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    ∃ D : IsotopyCell ℂ, D.A = box a b c d := by
  have cp : IsCompact (box a b c d) := isCompact_Icc.reProdIm isCompact_Icc
  have cv : Convex ℝ (box a b c d) :=
    ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
      ((convex_halfSpace_im_ge c).inter (convex_halfSpace_im_le d))
  have ctr : pt ((a+b)/2) ((c+d)/2) ∈ interior (box a b c d) :=
    inside.mpr ⟨⟨by change a < (a+b)/2; linarith,by change (a+b)/2 < b; linarith⟩,
      by change (c+d)/2 ∈ Ioo c d; constructor <;> linarith⟩
  obtain ⟨D,eq,_,_⟩ := convex_projected_cell (T := id) continuous_id
    (fun s hs => by rwa [image_id]) cp cv isOpen_univ (subset_univ _) injective_id.injOn ctr
  exact ⟨D,eq.trans (image_id _)⟩

private theorem exchange (D : IsotopyCell ℂ) (q : OpenPartialHomeomorph ℂ ℂ)
    (a : I → ℂ) (ca : Continuous a) (ia : Injective a) (src : ∀ t, a t ∈ q.source)
    (hx : a 0 ∈ frontier D.A) (hy : a 1 ∈ frontier D.A)
    (qx : q (a 0) = a 0) (qy : q (a 1) = a 1)
    (proper : ∀ t : I, 0 < t.val → t.val < 1 →
      a t ∈ interior D.A ∧ q (a t) ∈ interior D.A) :
    ∃ u : ℂ ≃ₜ ℂ, (∀ z ∉ interior D.A, u z = z) ∧ ∀ t, u (q (a t)) = a t := by
  have mem (t : I) : a t ∈ D.A ∧ q (a t) ∈ D.A := by
    rcases t.property.1.eq_or_lt with l|l
    · rw [show t = 0 from Subtype.ext l.symm,qx]
      exact ⟨D.closed.closure_subset hx.1,D.closed.closure_subset hx.1⟩
    rcases t.property.2.eq_or_lt with r|r
    · rw [show t = 1 from Subtype.ext r,qy]
      exact ⟨D.closed.closure_subset hy.1,D.closed.closure_subset hy.1⟩
    exact ⟨interior_subset (proper t l r).1,interior_subset (proper t l r).2⟩
  let x := D.e.symm ⟨a 0,(mem 0).1⟩
  let y := D.e.symm ⟨a 1,(mem 1).1⟩
  let A : Path x y := {
    toFun := fun t => D.e.symm ⟨a t,(mem t).1⟩
    continuous_toFun := D.e.symm.continuous.comp (ca.subtype_mk _)
    source' := rfl
    target' := rfl }
  let B : Path x y := {
    toFun := fun t => D.e.symm ⟨q (a t),(mem t).2⟩
    continuous_toFun := D.e.symm.continuous.comp
      ((q.continuousOn.comp_continuous ca src).subtype_mk _)
    source' := congrArg D.e.symm (Subtype.ext qx)
    target' := congrArg D.e.symm (Subtype.ext qy) }
  have pa (t) : (D.e (A t)).val = a t := congrArg Subtype.val (D.e.apply_symm_apply _)
  have pb (t) : (D.e (B t)).val = q (a t) := congrArg Subtype.val (D.e.apply_symm_apply _)
  have ai : Injective A := fun s t e => ia (by rw [← pa s,← pa t,e])
  have bi : Injective B := fun s t e => ia (q.injOn (src s) (src t) (by rw [← pb s,← pb t,e]))
  have bx : ‖x.val‖ = 1 := (D.boundary _).mp (by rw [← A.source,pa]; exact hx)
  have by' : ‖y.val‖ = 1 := (D.boundary _).mp (by rw [← A.target,pa]; exact hy)
  obtain ⟨u,_,act,away,bd⟩ := Surface.Bigon.surface_disk_arc_exchange (P := ∅) D.e
    (by simp) (fun z => (D.boundary z).mp) B A bi ai bx by'
    (fun t l r => (D.interior_iff _).mp (by rw [pb]; exact (proper t l r).2))
    (fun t l r => (D.interior_iff _).mp (by rw [pa]; exact (proper t l r).1))
  refine ⟨u,fun z hz => ?_,fun t => ?_⟩
  · by_cases m : z ∈ D.A
    · exact bd z ⟨subset_closure m,hz⟩
    · exact away z m
  · simpa only [pa,pb] using act t

private theorem horizontal {a b c d y : ℝ} (ab : a < b) (cy : c < y) (yd : y < d)
    (q : OpenPartialHomeomorph ℂ ℂ) (src : ∀ x ∈ Icc a b, pt x y ∈ q.source)
    (left : q (pt a y) = pt a y) (right : q (pt b y) = pt b y)
    (proper : ∀ x ∈ Ioo a b, q (pt x y) ∈ interior (box a b c d)) :
    ∃ u : ℂ ≃ₜ ℂ, (∀ z ∉ interior (box a b c d), u z = z) ∧
      ∀ x ∈ Icc a b, u (q (pt x y)) = pt x y := by
  obtain ⟨D,da⟩ := box_cell ab (cy.trans yd)
  let l (t : I) := a + (b-a) * t.val
  have l0 : l 0 = a := by simp [l]
  have l1 : l 1 = b := by simp [l]
  have lp (t : I) : l t ∈ Icc a b := by
    unfold l
    constructor <;> nlinarith [t.property.1,t.property.2]
  have li (s t : I) (eq : pt (l s) y = pt (l t) y) : s = t := by
    have h : l s = l t := congrArg Complex.re eq
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr ab).ne' (add_left_cancel h))
  have edge (x : ℝ) (hx : x = a ∨ x = b) : pt x y ∈ frontier D.A := by
    rw [D.closed.frontier_eq,da]
    have xm : x ∈ Icc a b := by rcases hx with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
    exact ⟨⟨xm,cy.le,yd.le⟩,fun h => by
      have m : x ∈ Ioo a b := (inside.mp h).1
      exact hx.elim m.1.ne' m.2.ne⟩
  have proper' (t : I) (l' : 0 < t.val) (r : t.val < 1) :
      pt (l t) y ∈ interior D.A ∧ q (pt (l t) y) ∈ interior D.A := by
    have m : l t ∈ Ioo a b := by unfold l; constructor <;> nlinarith
    rw [da]
    exact ⟨inside.mpr ⟨m,cy,yd⟩,proper _ m⟩
  have cl : Continuous l := by unfold l; fun_prop
  obtain ⟨u,off,key⟩ := exchange D q (fun t => pt (l t) y) (pt_cont cl continuous_const)
    li (fun t => src _ (lp t)) (edge _ (Or.inl l0)) (edge _ (Or.inr l1))
    (by rw [l0,left]) (by rw [l1,right]) proper'
  rw [da] at off
  refine ⟨u,off,fun x hx => ?_⟩
  let t : I := ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ab.le),
    (div_le_one (sub_pos.mpr ab)).mpr (by linarith [hx.2])⟩
  have eq : l t = x := by
    change a + (b-a)*((x-a)/(b-a)) = x
    rw [mul_div_cancel₀ _ (sub_pos.mpr ab).ne',add_sub_cancel]
  rw [← eq]
  exact key t

/-- Matching frontiers and one common interior point identify the
closed cells. This applies to partial homeomorphisms. -/
private theorem preserve_cell (D : IsotopyCell ℂ) (q : OpenPartialHomeomorph ℂ ℂ)
    (src : D.A ⊆ q.source) (fix : ∀ w ∈ frontier D.A, q w = w)
    (anchor : ∃ w ∈ interior D.A, q w ∈ interior D.A) :
    q '' D.A = D.A := by
  obtain ⟨im,bd⟩ := D.partial_image q src
  let E : IsotopyCell ℂ := {
    A := q '' D.A
    e := D.e.trans (q.homeomorphOfImageSubsetSource src rfl)
    boundary := fun z => (im.frontier (src (D.e z).property)).trans (D.boundary z) }
  have fe : frontier E.A = frontier D.A :=
    bd.symm.trans ((image_congr (g := id) fix).trans (image_id _))
  obtain ⟨x,hx,qx⟩ := anchor
  have ex : q x ∈ interior E.A := (im.interior (src (interior_subset hx))).mpr hx
  have inside' (A B : IsotopyCell ℂ) (f : frontier A.A = frontier B.A)
      (a : q x ∈ interior A.A) (b : q x ∈ interior B.A) : A.A ⊆ B.A := by
    rw [← A.regular,← B.regular]
    apply closure_mono
    refine A.interior_connected.isPreconnected.subset_of_closure_inter_subset
      isOpen_interior ⟨q x,a,b⟩ ?_
    rintro y ⟨hy,ya⟩
    rw [B.regular] at hy
    by_contra no
    have yb : y ∈ frontier B.A := ⟨subset_closure hy,no⟩
    exact (f.symm.subset yb).2 ya
  exact (inside' E D fe ex qx).antisymm (inside' D E fe.symm qx ex)

/-- Once the top and bottom are straight, the intermediate value
theorem on a vertical line locates a common interior point. -/
private theorem fill {a b d : ℝ} (ab : a < b) (dp : 0 < d)
    (q : OpenPartialHomeomorph ℂ ℂ) (src : box a b (-d) d ⊆ q.source)
    (wall : ∀ y ∈ Icc (-d) d, q (pt a y) = pt a y ∧ q (pt b y) = pt b y)
    (bot : ∀ x ∈ Icc a b, q (pt x (-d)) = pt x (-d))
    (top : ∀ x ∈ Icc a b, q (pt x d) = pt x d)
    (stay : ∀ x ∈ Ioo a b, ∀ y ∈ Icc (-d) d, (q (pt x y)).re ∈ Ioo a b) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ x ∈ box a b (-d) d, g x = q x) ∧
      ∀ x ∉ box a b (-d) d, g x = x := by
  have nd := neg_lt_self dp
  obtain ⟨D,da⟩ := box_cell ab nd
  have fix (w : ℂ) (hw : w ∈ frontier D.A) : q w = w := by
    rw [D.closed.frontier_eq,da] at hw
    have x : w.re ∈ Icc a b := hw.1.1
    have y : w.im ∈ Icc (-d) d := hw.1.2
    rcases x.1.eq_or_lt with h|l
    · exact (show q (pt w.re w.im) = pt w.re w.im by rw [← h]; exact (wall _ y).1)
    rcases x.2.eq_or_lt with h|r
    · exact (show q (pt w.re w.im) = pt w.re w.im by rw [h]; exact (wall _ y).2)
    rcases y.1.eq_or_lt with h|u
    · exact (show q (pt w.re w.im) = pt w.re w.im by rw [← h]; exact bot _ x)
    rcases y.2.eq_or_lt with h|v
    · exact (show q (pt w.re w.im) = pt w.re w.im by rw [h]; exact top _ x)
    exact (hw.2 (inside.mpr ⟨⟨l,r⟩,u,v⟩)).elim
  obtain ⟨x,xl,xr⟩ := exists_between ab
  have xm : x ∈ Icc a b := ⟨xl.le,xr.le⟩
  let F (y : ℝ) := (q (pt x y)).im
  have cf : ContinuousOn F (Icc (-d) d) := Complex.continuous_im.comp_continuousOn
    (q.continuousOn.comp (pt_cont continuous_const continuous_id').continuousOn
      (fun _ hy => src ⟨xm,hy⟩))
  have f0 : F (-d) = -d := congrArg Complex.im (bot _ xm)
  have f1 : F d = d := congrArg Complex.im (top _ xm)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc nd.le cf
    (show (0:ℝ) ∈ Icc (F (-d)) (F d) from ⟨by linarith,by linarith⟩)
  have ym : y ∈ Ioo (-d) d :=
    ⟨hy.1.lt_of_ne (by intro eq; rw [← eq,f0] at ey; linarith),
      hy.2.lt_of_ne (by intro eq; rw [eq,f1] at ey; linarith)⟩
  have anchor : ∃ w ∈ interior D.A, q w ∈ interior D.A := by
    rw [da]
    exact ⟨pt x y,inside.mpr ⟨⟨xl,xr⟩,ym⟩,inside.mpr ⟨stay _ ⟨xl,xr⟩ _ hy,
      show F y ∈ Ioo (-d) d by rw [ey]; exact ⟨neg_lt_zero.mpr dp,dp⟩⟩⟩
  have ds : D.A ⊆ q.source := da ▸ src
  let v := q.homeomorphOfImageSubsetSource ds (preserve_cell D q ds fix anchor)
  obtain ⟨g,act,off⟩ := Surface.Isotopy.extend_closed_homeomorph D.closed v
    (fun x hx => Subtype.ext (fix x.val hx))
  rw [← da]
  exact ⟨g,fun x hx => act ⟨x,hx⟩,off⟩

private theorem stays {B : Set ℂ} {u : ℂ ≃ₜ ℂ} (off : ∀ w ∉ B, u w = w) :
    MapsTo u B B := by
  intro w hw
  by_contra h
  exact h ((u.injective (off (u w) h)).symm ▸ hw)

private theorem ribbon {a b d r : ℝ} (ab : a < b) (dp : 0 < d) (dr : d < r)
    (p : OpenPartialHomeomorph ℂ ℂ) (src : box a b (-d) d ⊆ p.source)
    (wall : ∀ y ∈ Icc (-d) d, p (pt a y) = pt a y ∧ p (pt b y) = pt b y)
    (ctl : ∀ x ∈ Ioo a b, ∀ y ∈ Icc (-d) d, p (pt x y) ∈ interior (box a b (-r) r)) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ w ∈ box a b (-d) d, g w = p w) ∧
      ∀ w ∉ box a b (-r) r, g w = w := by
  let O := interior (box a b (-r) r)
  let T := interior (box a b (-d) r)
  have to' : T ⊆ O := fun _ hw => inside.mpr ⟨(inside.mp hw).1,
    (neg_lt_neg dr).trans (inside.mp hw).2.1,(inside.mp hw).2.2⟩
  have bot : -d ∈ Icc (-d) d := left_mem_Icc.mpr (neg_lt_self dp).le
  have top : d ∈ Icc (-d) d := right_mem_Icc.mpr (neg_lt_self dp).le
  obtain ⟨u,off,low⟩ := horizontal ab (neg_lt_neg dr) (by linarith : -d < r) p
    (fun _ hx => src ⟨hx,bot⟩) (wall _ bot).1 (wall _ bot).2 (fun x hx => ctl x hx _ bot)
  let q := p.trans u.toOpenPartialHomeomorph
  have src' : box a b (-d) d ⊆ q.source := fun _ m => ⟨src m,trivial⟩
  have qlo (x : ℝ) (hx : x ∈ Icc a b) : q (pt x (-d)) = pt x (-d) := low x hx
  have wall' (y : ℝ) (hy : y ∈ Icc (-d) d) :
      q (pt a y) = pt a y ∧ q (pt b y) = pt b y := by
    change u (p (pt a y)) = _ ∧ u (p (pt b y)) = _
    rw [(wall _ hy).1,(wall _ hy).2]
    exact ⟨off _ (fun h => lt_irrefl a (inside.mp h).1.1),
      off _ (fun h => lt_irrefl b (inside.mp h).1.2)⟩
  have qo (x : ℝ) (hx : x ∈ Ioo a b) (y : ℝ) (hy : y ∈ Icc (-d) d) :
      q (pt x y) ∈ O := stays off (ctl x hx y hy)
  have high (x : ℝ) (hx : x ∈ Ioo a b) : q (pt x d) ∈ T := by
    have im := inside.mp (qo x hx _ top)
    refine inside.mpr ⟨im.1,?_,im.2.2⟩
    by_contra! bad
    let F (s : ℝ) := (q (pt s d)).im
    have fx : F x ≤ -d := bad
    have fa : F a = d := congrArg Complex.im (wall' _ top).1
    have cf : ContinuousOn F (Icc a x) := Complex.continuous_im.comp_continuousOn
      (q.continuousOn.comp (pt_cont continuous_id' continuous_const).continuousOn
        (fun _ m => src' ⟨⟨m.1,m.2.trans hx.2.le⟩,top⟩))
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' hx.1.le cf
      (show -d ∈ Icc (F x) (F a) from ⟨fx,by linarith⟩)
    have sm : s ∈ Ioo a b := ⟨hs.1.lt_of_ne (by intro e; rw [← e,fa] at eq; linarith),
      hs.2.trans_lt hx.2⟩
    let z := (q (pt s d)).re
    have zm : z ∈ Icc a b := Ioo_subset_Icc_self (inside.mp (qo _ sm _ top)).1
    have hit : q (pt s d) = q (pt z (-d)) := by
      rw [qlo _ zm]
      exact Complex.ext rfl eq
    have e := q.injOn (src' ⟨Ioo_subset_Icc_self sm,top⟩) (src' (show pt z (-d) ∈ box a b (-d) d from ⟨zm,bot⟩)) hit
    exact (neg_lt_self dp).ne (congrArg Complex.im e.symm)
  obtain ⟨v,away,upper⟩ := horizontal ab (neg_lt_self dp) dr q
    (fun _ hx => src' ⟨hx,top⟩) (wall' _ top).1 (wall' _ top).2 high
  let q' := q.trans v.toOpenPartialHomeomorph
  have vo : ∀ w ∉ O, v w = w := fun w n => away w (fun m => n (to' m))
  have wall'' (y : ℝ) (hy : y ∈ Icc (-d) d) :
      q' (pt a y) = pt a y ∧ q' (pt b y) = pt b y := by
    change v (q (pt a y)) = _ ∧ v (q (pt b y)) = _
    rw [(wall' _ hy).1,(wall' _ hy).2]
    exact ⟨away _ (fun h => lt_irrefl a (inside.mp h).1.1),
      away _ (fun h => lt_irrefl b (inside.mp h).1.2)⟩
  have fixbot (x : ℝ) (hx : x ∈ Icc a b) : q' (pt x (-d)) = pt x (-d) := by
    change v (q (pt x (-d))) = _
    rw [qlo _ hx]
    exact away _ (fun h => lt_irrefl (-d) (inside.mp h).2.1)
  obtain ⟨g,act,no⟩ := fill ab dp q' (fun _ hx => ⟨src' hx,trivial⟩) wall'' fixbot upper
    (fun x hx y hy => (inside.mp (stays vo (qo x hx y hy))).1)
  refine ⟨(g.trans v.symm).trans u.symm,fun w hw => ?_,fun w hw => ?_⟩
  · change u.symm (v.symm (g w)) = p w
    rw [act w hw]
    exact (u.trans v).symm_apply_apply (p w)
  · have ow : w ∉ O := fun h => hw (interior_subset h)
    have outside : w ∉ box a b (-d) d := fun h => hw
      ⟨h.1,(neg_lt_neg dr).le.trans h.2.1,h.2.2.trans dr.le⟩
    change u.symm (v.symm (g w)) = w
    rw [no w outside,v.symm_apply_eq.mpr (vo w ow).symm,u.symm_apply_eq.mpr (off w ow).symm]

/-- A uniform vertical width over a compact interval. -/
private theorem thin {V : Set ℂ} {K : Set ℝ} (op : IsOpen V) (cp : IsCompact K)
    (sub : ∀ x ∈ K, (x:ℂ) ∈ V) :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ x ∈ K, pt x y ∈ V := by
  apply cp.eventually_forall_of_forall_eventually
  intro x hx
  have cc : Continuous (fun s : ℝ × ℝ => pt s.2 s.1) := pt_cont continuous_snd continuous_fst
  exact cc.continuousAt.eventually (op.eventually_mem (sub x hx))

private theorem trim {p : OpenPartialHomeomorph ℂ ℂ} {c : ℝ}
    (cp : 0 < c) (src : ∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ p.source)
    (inbox : ∀ x ∈ Ioo (0:ℝ) 1,
      0 < (p x).re ∧ (p x).re < 1 ∧ |(p x).im| < 1) :
    ∃ a : ℝ, 0 < a ∧ a < c ∧
      ∀ x ∈ Icc c (1-c), p x ∈ interior (box a (1-a) (-(1-a)) (1-a)) := by
  have ev : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ Icc c (1-c),
      p x ∈ interior (box a (1-a) (-(1-a)) (1-a)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have xm : x ∈ Ioo (0:ℝ) 1 := ⟨cp.trans_le hx.1,hx.2.trans_lt (by linarith)⟩
    obtain ⟨xr,rx,xi⟩ := inbox x xm
    obtain ⟨xl,xh⟩ := abs_lt.mp xi
    have pc : ContinuousAt (fun q : ℝ × ℝ => p q.2) (0,x) :=
      (p.continuousAt (src _ (Ioo_subset_Icc_self xm))).comp
        (f := fun q : ℝ × ℝ => (q.2:ℂ)) (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have pr := Complex.continuous_re.continuousAt.comp pc
    have pi := Complex.continuous_im.continuousAt.comp pc
    have pa := continuousAt_fst (p := ((0:ℝ),x))
    have pb := (continuousAt_const (y := (1:ℝ))).sub pa
    filter_upwards [pa.eventually_lt pr xr,pr.eventually_lt pb (by simpa using rx),
      pb.neg.eventually_lt pi (by simpa using xl),pi.eventually_lt pb (by simpa using xh)]
      with z hl hr hl' hr'
    exact inside.mpr ⟨⟨hl,hr⟩,hl',hr'⟩
  obtain ⟨a,⟨ha,hc⟩,ap⟩ :=
    (((ev.and (gt_mem_nhds cp)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a)).exists
  exact ⟨a,ap,hc,ha⟩

end Ribbon
open Ribbon

/-- A ribbon with fixed end germs extends with compact support inside
the open unit box. No quantitative closeness of the embedding is needed. -/
theorem ribbon_extension_compact (p : OpenPartialHomeomorph ℂ ℂ)
    (src : ∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ p.source)
    (h0 : ⇑p =ᶠ[𝓝 0] id) (h1 : ⇑p =ᶠ[𝓝 1] id)
    (inbox : ∀ x ∈ Ioo (0:ℝ) 1, 0 < (p x).re ∧ (p x).re < 1 ∧ |(p x).im| < 1) :
    ∃ (g : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧
      K ⊆ {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < 1} ∧
      (∀ z ∉ K, g z = z) ∧ ∀ x ∈ Icc (0:ℝ) 1, ⇑g =ᶠ[𝓝 (x:ℂ)] p := by
  let V := interior {z : ℂ | z ∈ p.source ∧ p z = z}
  have v0 : (0:ℂ) ∈ V := mem_interior_iff_mem_nhds.mpr
    (inter_mem (p.open_source.mem_nhds (by simpa using src 0 ⟨le_rfl,zero_le_one⟩)) h0)
  have v1 : (1:ℂ) ∈ V := mem_interior_iff_mem_nhds.mpr
    (inter_mem (p.open_source.mem_nhds (by simpa using src 1 ⟨zero_le_one,le_rfl⟩)) h1)
  have small : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), (x:ℂ) ∈ V ∧ ((1-x:ℝ):ℂ) ∈ V :=
    (Complex.continuous_ofReal.continuousAt.eventually
      (isOpen_interior.eventually_mem (by simpa using v0 : ((0:ℝ):ℂ) ∈ V))).and
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id')).continuousAt.eventually
        (isOpen_interior.eventually_mem (by simpa using v1 : ((1-0:ℝ):ℂ) ∈ V)))
  obtain ⟨c,cp,cv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (small.and (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  have zc := cv (mem_closedBall_zero_iff.mpr (show ‖c‖ ≤ c by
    rw [Real.norm_of_nonneg cp.le]))
  have ch : c < 1/2 := zc.2
  let K := Icc 0 c ∪ Icc (1-c) 1
  have kc : IsCompact K := isCompact_Icc.union isCompact_Icc
  have kv (x : ℝ) (hx : x ∈ K) : (x:ℂ) ∈ V := by
    rcases hx with h|h
    · exact (cv (mem_closedBall_zero_iff.mpr (by rw [Real.norm_of_nonneg h.1]; exact h.2 : ‖x‖ ≤ c))).1.1
    · have m : ‖1-x‖ ≤ c := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
        linarith [h.1]
      simpa only [sub_sub_cancel] using (cv (mem_closedBall_zero_iff.mpr m)).1.2
  obtain ⟨a,ap,ac,trimmed⟩ := trim cp src inbox
  let b := 1-a
  have ab : a < b := by unfold b; linarith
  have bp : 0 < b := ap.trans ab
  let O := box a b (-b) b
  let U := p.source ∩ p ⁻¹' interior O
  have op : IsOpen U := p.continuousOn.isOpen_inter_preimage p.open_source isOpen_interior
  have mu (x : ℝ) (hx : x ∈ Icc c (1-c)) : (x:ℂ) ∈ U :=
    ⟨src x ⟨cp.le.trans hx.1,hx.2.trans (by linarith)⟩,trimmed x hx⟩
  obtain ⟨d,dp,strip⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((thin (V := V) isOpen_interior kc kv).and (thin op isCompact_Icc mu)).and (gt_mem_nhds bp))
  have db : d < b := (strip (mem_closedBall_zero_iff.mpr
    (show ‖d‖ ≤ d by rw [Real.norm_of_nonneg dp.le]))).2
  have side (y : ℝ) (hy : y ∈ Icc (-d) d) (x : ℝ) (hx : x ∈ K) :
      pt x y ∈ p.source ∧ p (pt x y) = pt x y :=
    interior_subset ((strip (mem_closedBall_zero_iff.mpr (by
      rw [Real.norm_eq_abs]; exact abs_le.mpr hy : ‖y‖ ≤ d))).1.1 _ hx)
  have both (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc (-d) d) :
      pt x y ∈ p.source ∧ (x ∈ Ioo a b → p (pt x y) ∈ interior O) := by
    by_cases m : x ∈ Icc c (1-c)
    · have u := (strip (mem_closedBall_zero_iff.mpr (by
        rw [Real.norm_eq_abs]; exact abs_le.mpr hy : ‖y‖ ≤ d))).1.2 x m
      exact ⟨u.1,fun _ => u.2⟩
    · have k : x ∈ K := by
        rcases lt_or_ge x c with h|h
        · exact Or.inl ⟨ap.le.trans hx.1,h.le⟩
        · exact Or.inr ⟨le_of_not_ge (fun j => m ⟨h,j⟩),hx.2.trans (by unfold b; linarith)⟩
      obtain ⟨s,e⟩ := side y hy x k
      refine ⟨s,fun h => ?_⟩
      rw [e]
      exact inside.mpr ⟨h,(neg_lt_neg db).trans_le hy.1,hy.2.trans_lt db⟩
  have wall (y : ℝ) (hy : y ∈ Icc (-d) d) :
      p (pt a y) = pt a y ∧ p (pt b y) = pt b y :=
    ⟨(side y hy a (Or.inl ⟨ap.le,ac.le⟩)).2,
      (side y hy b (Or.inr (by unfold b; constructor <;> linarith))).2⟩
  obtain ⟨g,act,off⟩ := ribbon ab dp db p
    (fun z hz => (both z.re hz.1 z.im hz.2).1) wall
    (fun x hx y hy => (both x (Ioo_subset_Icc_self hx) y hy).2 hx)
  refine ⟨g,O,isCompact_Icc.reProdIm isCompact_Icc,?_,off,fun x hx => ?_⟩
  · intro w hw
    have bl : b < 1 := by unfold b; linarith
    exact ⟨ap.trans_le hw.1.1,hw.1.2.trans_lt bl,
      abs_lt.mpr ⟨(neg_lt_neg bl).trans_le hw.2.1,hw.2.2.trans_lt bl⟩⟩
  · have near : (x:ℂ) ∈ interior (box a b (-d) d) ∪ V := by
      by_cases h : x ∈ Ioo a b
      · exact Or.inl (inside.mpr ⟨h,neg_lt_zero.mpr dp,dp⟩)
      · apply Or.inr
        apply kv
        rcases le_or_gt x a with l|l
        · exact Or.inl ⟨hx.1,l.trans ac.le⟩
        · exact Or.inr ⟨(show 1-c ≤ b by unfold b; linarith).trans
            (le_of_not_gt (fun r => h ⟨l,r⟩)),hx.2⟩
    have ny : (x:ℂ) ∈ Complex.im ⁻¹' Ioo (-d) d := ⟨neg_lt_zero.mpr dp,dp⟩
    filter_upwards [(isOpen_interior.union isOpen_interior).mem_nhds near,
      (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds ny] with w hw wy
    by_cases s : w ∈ box a b (-d) d
    · exact act w s
    · have vw := hw.resolve_left (fun m => s (interior_subset m))
      have no : w ∉ O := fun m => s ⟨m.1,Ioo_subset_Icc_self wy⟩
      exact (off w no).trans (interior_subset vw).2.symm

/-- Extension as germs both along the axis and outside the open box. -/
theorem ribbon_extension (p : OpenPartialHomeomorph ℂ ℂ)
    (src : ∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ p.source)
    (h0 : ⇑p =ᶠ[𝓝 0] id) (h1 : ⇑p =ᶠ[𝓝 1] id)
    (inbox : ∀ x ∈ Ioo (0:ℝ) 1, 0 < (p x).re ∧ (p x).re < 1 ∧ |(p x).im| < 1) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ x ∈ Icc (0:ℝ) 1, ⇑g =ᶠ[𝓝 (x:ℂ)] p) ∧
      ∀ z ∉ {w : ℂ | 0 < w.re ∧ w.re < 1 ∧ |w.im| < 1}, ⇑g =ᶠ[𝓝 z] id := by
  obtain ⟨g,K,cp,sub,off,eq⟩ := ribbon_extension_compact p src h0 h1 inbox
  exact ⟨g,eq,fun _ hz => (cp.isClosed.isOpen_compl.eventually_mem
    (fun h => hz (sub h))).mono fun z m => off z m⟩

end Teichmuller.Gardiner
end
