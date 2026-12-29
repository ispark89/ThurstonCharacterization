/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.ReturnCap
public import Foundations.SurfaceTopology.Separation.ReturnGap

@[expose] public section
open HyperbolicSurface.Representatives Surface.Intersection Surface.Separation Surface.Curves
/-! # Extracting an innermost empty cap

Count left endpoints of excursions entering a cap, in a fixed bounded
window of the parametrizing line. Choosing a further crosscut in that
cap removes at least its own left endpoint from the count. This also
works if successive arcs have a common endpoint.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Bigon
open Pants

variable {C D U V T P : Set Y} {p : Y} {f : ℝ → Y} {α : I → Y}

private theorem cap_sub (cut : SphereCut D p T U V) :
    U ⊆ side D p \ T := subset_union_left.trans cut.cover.subset

/-- A gap between consecutive meetings of a simple curve with D cannot
partially overlap a crosscut drawn on the same curve. -/
private theorem gap_clear (hf : Simple f)
    (ca : Continuous α) (ia : Injective α) (sub : range α ⊆ range f)
    (ad : α 0 ∈ D) (bd : α 1 ∈ D)
    {a b s : ℝ} (hs : s ∈ Ioo a b) (miss : f s ∉ range α)
    (gap : ∀ t ∈ Ioo a b, f t ∉ D) :
    ∀ t ∈ Ioo a b, f t ∉ range α := by
  rintro t ht ⟨u,hu⟩
  let g := Set.IccExtend (show (0:ℝ) ≤ 1 from zero_le_one) α
  have ge (z : I) : g z.val = α z := Set.IccExtend_of_mem _ _ z.property
  have gs : range g ⊆ range f := by unfold g; rw [Set.IccExtend_range];exact sub
  obtain ⟨L,lu,eq⟩ := hf.lift (continuous_IccExtend_iff.mpr ca) gs u.val t
    (hu.symm.trans (ge u).symm)
  let A (x : I) := L x.val
  change A u = t at lu
  have lc : Continuous A := L.continuous.comp continuous_subtypeVal
  have lift (z : I) : f (A z) = α z := (eq _).trans (ge z)
  have li : Injective A := by
    intro x y h
    exact ia ((lift x).symm.trans ((congrArg f h).trans (lift y)))
  have cover {i j : I} (left : A i ≤ A u) (right : A u ≤ A j)
      (di : α i ∈ D) (dj : α j ∈ D) : False := by
    have low : A i ≤ a := by
      by_contra! h
      exact gap (A i) ⟨h,left.trans_lt (lu.symm ▸ ht.2)⟩ ((lift i).symm ▸ di)
    have high : b ≤ A j := by
      by_contra! h
      exact gap (A j) ⟨lt_of_lt_of_le (lu.symm ▸ ht.1) right,h⟩ ((lift j).symm ▸ dj)
    obtain ⟨z,_,zs⟩ := isPreconnected_univ.intermediate_value (mem_univ i) (mem_univ j)
      lc.continuousOn (show s ∈ Icc (A i) (A j) from ⟨low.trans hs.1.le,hs.2.le.trans high⟩)
    exact miss ⟨z,(lift z).symm.trans (congrArg f zs)⟩
  rcases lc.strictMono_of_inj_boundedOrder' li with m|m
  · exact cover (m.monotone bot_le) (m.monotone le_top) ad bd
  · exact cover (m.antitone le_top) (m.antitone bot_le) bd ad

/-- Any portion of the second circle inside a cap belongs to an entire
excursion of that circle between consecutive boundary meetings. -/
theorem _root_.Surface.Separation.SphereCut.inner_gap (cut : SphereCut D p (range α) U V)
    (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (ca : Continuous α) (ia : Injective α) (sub : range α ⊆ range f)
    (ad : α 0 ∈ D) (bd : α 1 ∈ D) (meet : (range f ∩ U).Nonempty) :
    ∃ a b : ℝ, a ∈ Ioo (-2) 2 ∧ a < b ∧ b < a + 1 ∧ f a ∈ D ∧ f b ∈ D ∧
      ∀ t ∈ Ioo a b, f t ∈ U := by
  obtain ⟨_,⟨r,rfl⟩,ru⟩ := meet
  obtain ⟨s,es⟩ := covers_I hf.period r
  have su : f s.val ∈ U := es.symm ▸ ru
  have sd : f s.val ∉ D := side_sub _ _ (cap_sub cut su).1
  have two : (range f ∩ D).Nontrivial :=
    ⟨_,⟨sub (mem_range_self 0),ad⟩,_,⟨sub (mem_range_self 1),bd⟩,ia.ne zero_ne_one⟩
  obtain ⟨t,et⟩ := sub (mem_range_self (f := α) 0)
  obtain ⟨w,ew⟩ := covers_I hf.period t
  have wd : f w.val ∈ D := (ew.trans et).symm ▸ ad
  have wit : ∃ z ∈ Icc (s.val - 1) s.val, f z ∈ D := by
    rcases le_total w.val s.val with h|h
    · exact ⟨w.val,⟨by linarith [s.property.2,w.property.1],h⟩,wd⟩
    · exact ⟨w.val-1,⟨by linarith,by linarith [s.property.1,w.property.2]⟩,by
        rw [hf.period.sub_eq];exact wd⟩
  obtain ⟨z,hz,zd⟩ := wit
  have cl := (closed_of_circle hd).preimage hf.cont
  obtain ⟨a,⟨ha,da⟩,mx⟩ := (isCompact_Icc.inter_right cl).exists_isMaxOn
    (show (Icc (s.val-1) s.val ∩ f ⁻¹' D).Nonempty from ⟨z,hz,zd⟩) continuousOn_id
  obtain ⟨b,⟨hb,db⟩,mn⟩ := (isCompact_Icc.inter_right cl).exists_isMinOn
    (show (Icc s.val (s.val+1) ∩ f ⁻¹' D).Nonempty from
      ⟨z+1,⟨by linarith [hz.1],by linarith [hz.2]⟩,by
        change f (z+1) ∈ D; rw [hf.period];exact zd⟩) continuousOn_id
  change f a ∈ D at da
  change f b ∈ D at db
  have l : a < s.val := ha.2.lt_of_ne (fun e => sd (e ▸ da))
  have u : s.val < b := hb.1.lt_of_ne (fun e => sd (e.symm ▸ db))
  have gap : ∀ t ∈ Ioo a b, f t ∉ D := by
    intro v hv dv
    rcases le_total v s.val with m|m
    · exact hv.1.not_ge (mx (show v ∈ Icc (s.val-1) s.val ∩ f ⁻¹' D from
        ⟨⟨ha.1.trans hv.1.le,m⟩,dv⟩))
    · exact hv.2.not_ge (mn (show v ∈ Icc s.val (s.val+1) ∩ f ⁻¹' D from
        ⟨⟨m,hv.2.le.trans hb.2⟩,dv⟩))
  have ab := l.trans u
  have safe := gap_clear hf ca ia sub ad bd ⟨l,u⟩ (cap_sub cut su).2 gap
  have conn : IsPreconnected (f '' Ioo a b) := isPreconnected_Ioo.image f hf.cont.continuousOn
  have x : f s.val ∈ f '' Ioo a b := ⟨_,⟨l,u⟩,rfl⟩
  have part : f '' Ioo a b ⊆ side D p := by
    rw [show side D p = side D (f s.val) from connectedComponentIn_eq (cap_sub cut su).1]
    apply conn.subset_connectedComponentIn x
    rintro _ ⟨t,ht,rfl⟩
    exact gap _ ht
  have all : f '' Ioo a b ⊆ U ∪ V := by
    rw [cut.cover]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨part ⟨_,ht,rfl⟩,safe _ ht⟩
  have good := conn.subset_left_of_subset_union cut.open_left cut.open_right cut.disjoint all
    ⟨_,x,su⟩
  refine ⟨a,b,⟨by linarith [ha.1,s.property.1],by linarith [s.property.2]⟩,
    ab,(hf.gap_lt_period two ab gap).1,da,db,?_⟩
  exact fun t ht => good ⟨_,ht,rfl⟩

/-- If a second crosscut has its interior entirely in the first cap,
one of its two regions is contained in that cap. -/
theorem _root_.Surface.Separation.SphereCut.nested {β : I → Y} (cut : SphereCut D p T U V)
    (first : β 0 ∈ D) (last : β 1 ∈ D)
    (inside : ∀ t : I, 0 < t.val → t.val < 1 → β t ∈ U)
    {A B : Set Y} (other : SphereCut D p (range β) A B) :
    A ⊆ U ∨ B ⊆ U := by
  have sub : V ⊆ A ∪ B := by
    rw [other.cover]
    intro y hy
    refine ⟨(cap_sub cut.swap hy).1,?_⟩
    rintro ⟨t,rfl⟩
    have nd := side_sub _ _ (cap_sub cut.swap hy).1
    rcases t.property.1.eq_or_lt with h|h
    · exact nd ((show t = 0 from Subtype.ext h.symm).symm ▸ first)
    rcases t.property.2.eq_or_lt with h'|h'
    · exact nd ((show t = 1 from Subtype.ext h').symm ▸ last)
    exact disjoint_left.mp cut.disjoint (inside t h h') hy
  have good {X : Set Y} (op : IsOpen X) (sx : X ⊆ side D p) (av : Disjoint X V) :
      X ⊆ U := by
    intro x hx
    have xt : x ∉ T := by
      intro xt
      have front := (cut.seam.symm.subset xt).2
      obtain ⟨y,hy,hv⟩ := mem_closure_iff.mp front.1 _ op hx
      exact disjoint_left.mp av hy hv
    exact (cut.cover.symm.subset ⟨sx hx,xt⟩).resolve_right (disjoint_left.mp av hx)
  rcases cut.connected_right.isPreconnected.subset_or_subset other.open_left other.open_right
      other.disjoint sub with a|b
  · exact Or.inr (good other.open_right (fun _ h => (cap_sub other.swap h).1)
      (other.disjoint.symm.mono_right a))
  · exact Or.inl (good other.open_left (fun _ h => (cap_sub other h).1)
      (other.disjoint.mono_right b))

private def active (f : ℝ → Y) (D U : Set Y) : Set ℝ :=
  {a | a ∈ Ioo (-2) 2 ∧ f a ∈ D ∧ ∃ b, a < b ∧ ∀ t ∈ Ioo a b, f t ∈ U}

private theorem cap_step (cut : SphereCut D p (range α) U V)
    (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (ca : Continuous α) (ia : Injective α) (sub : range α ⊆ range f)
    (ad : α 0 ∈ D) (bd : α 1 ∈ D) (meet : (range f ∩ U).Nonempty) :
    ∃ (β : I → Y) (A B : Set Y), Continuous β ∧ Injective β ∧ range β ⊆ range f ∧
      β 0 ∈ D ∧ β 1 ∈ D ∧ (∀ t : I, 0 < t.val → t.val < 1 → β t ∈ side D p) ∧
      SphereCut D p (range β) A B ∧ A ⊆ U ∧ active f D A ⊂ active f D U := by
  obtain ⟨a,b,wa,ab,short,fa,fb,inner⟩ := cut.inner_gap hf hd ca ia sub ad bd meet
  let r (t : I) := a + (b-a)*t.val
  let β := f ∘ r
  have cr : Continuous r := by unfold r; fun_prop
  have cb : Continuous β := hf.cont.comp cr
  have l : β 0 ∈ D := by simpa [β,r] using fa
  have u : β 1 ∈ D := by simpa [β,r] using fb
  have pos := sub_pos.mpr ab
  have bdR (t : I) : a ≤ r t ∧ r t ≤ b := by
    unfold r
    exact ⟨le_add_of_nonneg_right (mul_nonneg pos.le t.property.1),
      by linarith [mul_le_of_le_one_right pos.le t.property.2]⟩
  have bi : Injective β := by
    intro t s h
    obtain ⟨k,hk⟩ := hf.inj (r t) (r s) h
    have lo : (-1:ℤ) < k := by
      have : (-1:ℝ) < k := by linarith [(bdR s).2,(bdR t).1]
      exact_mod_cast this
    have hi : k < 1 := by
      have : (k:ℝ) < 1 := by linarith [(bdR s).1,(bdR t).2]
      exact_mod_cast this
    have k0 : k = 0 := by omega
    have rt : r t = r s := by simpa [k0] using hk
    exact Subtype.ext (mul_left_cancel₀ pos.ne' (add_left_cancel rt))
  have mid (t : I) (t0 : 0 < t.val) (t1 : t.val < 1) : β t ∈ U := by
    apply inner
    exact ⟨lt_add_of_pos_right a (mul_pos pos t0),by
      unfold r; linarith [mul_lt_of_lt_one_right pos t1]⟩
  have mid' (t : I) (t0 : 0 < t.val) (t1 : t.val < 1) : β t ∈ side D p :=
    (cap_sub cut (mid t t0 t1)).1
  obtain ⟨A,B,h⟩ := sphere_crosscut hd hp cb bi l u mid'
  have good {X W : Set Y} (cx : SphereCut D p (range β) X W) (sx : X ⊆ U) :
      active f D X ⊂ active f D U := by
    have mono : active f D X ⊆ active f D U := by
      rintro t ⟨wt,dt,s,ts,inside⟩
      exact ⟨wt,dt,s,ts,fun z hz => sx (inside z hz)⟩
    refine (ssubset_iff_of_subset mono).mpr ⟨a,⟨wa,fa,b,ab,inner⟩,?_⟩
    rintro ⟨_,_,c,ac,near⟩
    obtain ⟨y,ay,yc⟩ := exists_between (lt_min ab ac)
    have yb := yc.trans_le (min_le_left _ _)
    have yx := near y ⟨ay,yc.trans_le (min_le_right _ _)⟩
    apply (cap_sub cx yx).2
    let t : I := ⟨(y-a)/(b-a),div_nonneg (sub_nonneg.mpr ay.le) pos.le,
      (div_le_one pos).mpr (sub_le_sub_right yb.le _)⟩
    have ty : r t = y := by
      change a + (b-a)*((y-a)/(b-a)) = _
      rw [mul_div_cancel₀ _ pos.ne'];ring
    exact ⟨t,congrArg f ty⟩
  have ran : range β ⊆ range f := by rintro _ ⟨t,rfl⟩;exact ⟨r t,rfl⟩
  rcases cut.nested l u mid h with ha|hb
  · exact ⟨β,A,B,cb,bi,ran,l,u,mid',h,ha,good h ha⟩
  · exact ⟨β,B,A,cb,bi,ran,l,u,mid',h.swap,hb,good h.swap hb⟩

/-- In any cap cut off by an arc of a simple transverse circle, there is
a smaller or equal cap cut off by that circle with empty interior relative
to the curve. In particular, exclusion of marked points is inherited. -/
theorem _root_.Surface.Separation.SphereCut.innermost (cut : SphereCut D p (range α) U V)
    (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (cross : CrossesLocally (range f) D) (ca : Continuous α) (ia : Injective α)
    (sub : range α ⊆ range f) (ad : α 0 ∈ D) (bd : α 1 ∈ D)
    (inside : ∀ t : I, t ≠ 0 → t ≠ 1 → α t ∈ side D p) :
    ∃ (β : I → Y) (A B : Set Y), Continuous β ∧ Injective β ∧ range β ⊆ range f ∧
      β 0 ∈ D ∧ β 1 ∈ D ∧ (∀ t : I, t ≠ 0 → t ≠ 1 → β t ∈ side D p) ∧
      SphereCut D p (range β) A B ∧ A ⊆ U ∧ Disjoint A (range f) := by
  classical
  let good (n : ℕ) := ∃ (β : I → Y) (A B : Set Y), Continuous β ∧ Injective β ∧
    range β ⊆ range f ∧ β 0 ∈ D ∧ β 1 ∈ D ∧
    (∀ t : I, t ≠ 0 → t ≠ 1 → β t ∈ side D p) ∧
    SphereCut D p (range β) A B ∧ A ⊆ U ∧ (active f D A).ncard = n
  have start : ∃ n, good n := ⟨_,α,U,V,ca,ia,sub,ad,bd,inside,cut,Set.Subset.rfl,rfl⟩
  obtain ⟨β,A,B,cb,ib,sb,b0,b1,mid,h,au,num⟩ := Nat.find_spec start
  refine ⟨β,A,B,cb,ib,sb,b0,b1,mid,h,au,?_⟩
  by_contra hit
  obtain ⟨γ,W,X,cg,ig,sg,g0,g1,arc,k,wa,strict⟩ :=
    cap_step h hf hd hp cb ib sb b0 b1 (not_disjoint_iff.mp (mt (fun e => e.symm) hit))
  have fin : (active f D A).Finite :=
    (hf.finite_hits hd cross (-2) 2).subset (fun _ m => ⟨m.1,m.2.1⟩)
  have lower : Nat.find start ≤ (active f D W).ncard :=
    Nat.find_min' start ⟨γ,W,X,cg,ig,sg,g0,g1,
      fun t l r => arc t (t.property.1.lt_of_ne (fun e => l (Subtype.ext e.symm)))
        (t.property.2.lt_of_ne (fun e => r (Subtype.ext e))),k,wa.trans au,rfl⟩
  exact (ncard_lt_ncard strict fin).not_ge (num.symm ▸ lower)

/-- Local crossing excludes extra points on the boundary arc along D. -/
theorem _root_.Surface.Separation.SphereCut.empty_frontier (cut : SphereCut D p (range α) U V)
    (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ) (cross : CrossesLocally C D)
    (ca : Continuous α) (sub : range α ⊆ C) (empty : Disjoint U C) :
    closure U ∩ C = range α := by
  refine Set.Subset.antisymm ?_ (fun _ h => ⟨(cut.seam.symm.subset h).1.1,sub h⟩)
  rintro x ⟨cl,xc⟩
  have front : x ∈ frontier U := ⟨cl,fun m => disjoint_left.mp empty (interior_subset m) xc⟩
  by_contra outside
  have xd : x ∈ D := (cut.edges.subset (Or.inl front)).resolve_right outside
  have nv : x ∉ closure V := by
    intro xv
    have v : x ∈ frontier V :=
      ⟨xv,fun m => side_sub _ _ (cap_sub cut.swap (interior_subset m)).1 xd⟩
    exact outside (cut.seam.subset ⟨front,v⟩)
  have near := cross.approach (x := x) (z := p) ⟨xc,xd⟩ (circle_subset_closure_side hd hp xd)
  have op : IsOpen ((closure V)ᶜ ∩ (range α)ᶜ) :=
    isClosed_closure.isOpen_compl.inter (isCompact_range ca).isClosed.isOpen_compl
  obtain ⟨y,⟨yv,ya⟩,yc,yd⟩ := mem_closure_iff.mp near _ op ⟨nv,outside⟩
  have yu := (cut.cover.symm.subset ⟨yd,ya⟩).resolve_right (fun m => yv (subset_closure m))
  exact disjoint_left.mp empty yu yc

/-- Extract an empty bigon avoiding the marked points, with precisely its
two corners in the intersection of the two curves. -/
theorem innermost_cap (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (ca : Continuous α) (ia : Injective α)
    (sub : range α ⊆ range f) (ad : α 0 ∈ D) (bd : α 1 ∈ D) (hp : p ∈ Dᶜ)
    (inside : ∀ t : I, t ≠ 0 → t ≠ 1 → α t ∈ side D p)
    (cut : SphereCut D p (range α) U V) (av : Disjoint (closure U) P) :
    ∃ (β : I → Y) (A B : Set Y), Continuous β ∧ Injective β ∧ range β ⊆ range f ∧
      β 0 ∈ D ∧ β 1 ∈ D ∧ (∀ t : I, t ≠ 0 → t ≠ 1 → β t ∈ side D p) ∧
      SphereCut D p (range β) A B ∧ Disjoint (closure A) P ∧
      Disjoint A (range f) ∧ closure A ∩ range f = range β ∧
      closure A ∩ range f ∩ D = {β 0,β 1} := by
  obtain ⟨β,A,B,cb,ib,sb,b0,b1,mid,h,au,empty⟩ :=
    cut.innermost hf hd hp cross ca ia sub ad bd inside
  have eq := h.empty_frontier hd hp cross cb sb empty
  refine ⟨β,A,B,cb,ib,sb,b0,b1,mid,h,av.mono_left (closure_mono au),empty,eq,?_⟩
  rw [eq]
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,d⟩
    by_cases zero : t = 0
    · exact Or.inl (congrArg β zero)
    by_cases one : t = 1
    · exact Or.inr (congrArg β one)
    exact (side_sub _ _ (mid t zero one) d).elim
  · rintro (rfl|rfl)
    · exact ⟨mem_range_self _,b0⟩
    · exact ⟨mem_range_self _,b1⟩

end Surface.Bigon
end
