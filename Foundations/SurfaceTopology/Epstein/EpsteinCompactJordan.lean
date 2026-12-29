/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRegion
public import Foundations.SurfaceTopology.Epstein.EpsteinSeparate
public import Foundations.SurfaceTopology.Epstein.EpsteinFront
/-!
# A compact side for a Jordan curve

On a simply connected surface a compact contraction traps one whole side.
In a straightening chart a complex-valued test function has two zeros and
crosses the negative axis exactly once on the curve. A logarithm on the
curve is therefore impossible. Moving the zeros within the complementary
components finishes the argument without a global collar.
-/
@[expose] public section
open HyperbolicSurface.Representatives
open Set Function Topology Surface Thurston Metric Filter
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {C A B : Set S}

theorem Jordan.punctured (j : Jordan C) (x : C) :
    IsPreconnected ({x}ᶜ : Set C) := by
  let f := walk j.some.symm
  have hf : Simple f := walk_simple _
  have hr : range f = C := walk_range _
  let v : ℝ → C := fun t => ⟨f t,hr.subset (mem_range_self t)⟩
  obtain ⟨t,ht⟩ := hr.symm.subset x.property
  have e : v t = x := Subtype.ext ht
  have eq : v '' Ioo t (t+1) = {x}ᶜ := by
    ext y
    constructor
    · rintro ⟨u,⟨lo,hi⟩,rfl⟩ (h : v u = x)
      obtain ⟨n,hn⟩ := hf.inj u t (congrArg Subtype.val (h.trans e.symm))
      have a : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
      have b : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
      omega
    · intro h
      obtain ⟨u,hu⟩ := hr.symm.subset y.property
      obtain ⟨n,⟨l,r⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) u t
      have p : v (u-n • (1:ℝ)) = y := Subtype.ext (((hf.period.zsmul n).sub_eq u).trans hu)
      exact ⟨_,⟨l.lt_of_ne (fun k => h (p.symm.trans ((congrArg v k.symm).trans e))),r⟩,p⟩
  rw [← eq]
  exact isPreconnected_Ioo.image v (hf.cont.subtype_mk _).continuousOn

private def Crossing (C : Set S) (x : S) (F : S → ℂ) : Prop :=
  F x = -1 ∧ (∀ y ∈ C, y ≠ x → F y ∈ Complex.slitPlane) ∧
  ∀ U ∈ 𝓝 x, (∃ y ∈ C ∩ U, 0 < (F y).im) ∧ (∃ y ∈ C ∩ U, (F y).im < 0)

private theorem Crossing.no_log {x : S} {F : S → ℂ} (h : Crossing C x F)
    (j : Jordan C) (hx : x ∈ C) (L : C(C,ℂ)) (ex : ∀ y : C, Complex.exp (L y) = F y) :
    False := by
  let p : C := ⟨x,hx⟩
  let b (y : C) := L y - L p
  have cb : Continuous b := L.continuous.sub continuous_const
  have eb (y : C) : Complex.exp (b y) = -F y := by
    unfold b
    rw [Complex.exp_sub,ex,ex,show F p = -1 from h.1,div_neg,div_one]
  let a (y : C) := (b y).im
  have ca : Continuous a := Complex.continuous_im.comp cb
  have zero : a p = 0 := by simp [a,b]
  have n : a ⁻¹' Ioo (-Real.pi) Real.pi ∈ 𝓝 (⟨x,hx⟩:C) :=
    ca.continuousAt.preimage_mem_nhds (by rw [show (⟨x,hx⟩:C) = p from rfl,zero]
                                          exact Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
  rw [nhds_subtype_eq_comap] at n
  obtain ⟨U,u,s⟩ := mem_comap.mp n
  obtain ⟨⟨y,⟨yc,yu⟩,pos⟩,⟨z,⟨zc,zu⟩,neg⟩⟩ := h.2.2 U u
  let i : C := ⟨y,yc⟩
  let k : C := ⟨z,zc⟩
  have ai : a i < 0 := by
    by_contra! m
    have si := Real.sin_nonneg_of_nonneg_of_le_pi m (s (show i ∈ Subtype.val ⁻¹' U from yu)).2.le
    have v : 0 ≤ (Complex.exp (b i)).im := by
      rw [Complex.exp_im]; exact mul_nonneg (Real.exp_pos _).le si
    rw [eb,Complex.neg_im] at v
    exact (neg_neg_of_pos pos).not_ge v
  have ak : 0 < a k := by
    by_contra! m
    have sk := Real.sin_nonpos_of_nonpos_of_neg_pi_le m (s (show k ∈ Subtype.val ⁻¹' U from zu)).1.le
    have v : (Complex.exp (b k)).im ≤ 0 := by
      rw [Complex.exp_im]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le sk
    rw [eb,Complex.neg_im] at v
    exact (neg_pos.mpr neg).not_ge v
  have ip : i ∈ ({p}ᶜ : Set C) := fun e => ai.ne ((congrArg a e).trans zero)
  have kp : k ∈ ({p}ᶜ : Set C) := fun e => ak.ne' ((congrArg a e).trans zero)
  obtain ⟨w,wp,aw⟩ := (j.punctured p).intermediate_value ip kp ca.continuousOn
    (show (0:ℝ) ∈ Icc (a i) (a k) from ⟨ai.le,ak.le⟩)
  have bad := h.2.1 w w.property (fun e => wp (Subtype.ext e))
  change (b w).im = 0 at aw
  have r := congrArg Complex.re (eb w)
  have m := congrArg Complex.im (eb w)
  rw [Complex.exp_re,aw,Real.cos_zero,mul_one,Complex.neg_re] at r
  rw [Complex.exp_im,aw,Real.sin_zero,mul_zero,Complex.neg_im] at m
  exact bad.elim (fun e => (neg_neg_of_pos e).not_ge (r ▸ (Real.exp_pos _).le))
    (fun e => e (neg_eq_zero.mp m.symm))

variable [T2Space S]

private theorem Crossing.forced_zero [SimplyConnectedSpace S] {x : S} {F : S → ℂ}
    (h : Crossing C x F) (j : Jordan C) (hx : x ∈ C) :
    ∃ K : Set S, IsCompact K ∧
      ∀ G : C(S,ℂ), EqOn G F C → ∃ y ∈ K, G y = 0 := by
  have hf := walk_simple j.some.symm
  obtain ⟨K,k,v,hv,proj,z,n⟩ := compact_filling hf (simple_null hf)
  have rg : Subtype.val '' range v = C := by rw [← range_comp,proj,walk_range]
  have sub : C ⊆ K := by rw [← rg]; exact image_subset_iff.mpr (fun w _ => w.property)
  refine ⟨K,k,fun G val => ?_⟩
  by_contra! no
  have free : Free ∅ v (fun _ => z) := free_iff.mpr (Or.inl n)
  obtain ⟨L,hL⟩ := free.small_log hv (G ∘ Subtype.val)
    (G.continuous.comp continuous_subtypeVal).continuousOn (fun y _ => no y y.property)
    (G z) (no z z.property) (by simp [no z z.property])
  let a (y : C) : K := ⟨y,sub y.property⟩
  have m (y) : a y ∈ range v := by
    rw [← (Subtype.val_injective.mem_set_image (a:=a y)),rg]
    exact y.property
  let b : C(C,range v) := ⟨fun y => ⟨a y,m y⟩,
    (continuous_subtypeVal.subtype_mk (fun y : C => (a y).property)).subtype_mk m⟩
  exact h.no_log j hx (L.comp b) (fun y => (hL (b y)).trans (val y.property))

variable [ChartedSpace Plane S]

private theorem Crossing.compact_side [SimplyConnectedSpace S] {x p q : S} {F : C(S,ℂ)}
    (h : Crossing C x F) (j : Jordan C) (hx : x ∈ C) (s : Split C A B)
    (ca : IsConnected A) (cb : IsConnected B) (a : p ∈ A) (b : q ∈ B)
    (hz : ∀ y, F y = 0 → y = p ∨ y = q) :
    IsCompact (closure A) ∨ IsCompact (closure B) := by
  obtain ⟨K,k,zero⟩ := h.forced_zero j hx
  by_cases l : A ⊆ K
  · exact Or.inl (k.of_isClosed_subset isClosed_closure (closure_minimal l k.isClosed))
  by_cases r : B ⊆ K
  · exact Or.inr (k.of_isClosed_subset isClosed_closure (closure_minimal r k.isClosed))
  obtain ⟨i,hi,ni⟩ := not_subset.mp l
  obtain ⟨w,hw,nw⟩ := not_subset.mp r
  obtain ⟨u,ui,uf⟩ := move_on s.oa ca.isPreconnected Subset.rfl hi a
  obtain ⟨v,vw,vf⟩ := move_on s.ob cb.isPreconnected Subset.rfl hw b
  let G : C(S,ℂ) := ⟨F ∘ v ∘ u,F.continuous.comp (v.continuous.comp u.continuous)⟩
  have agree : EqOn G F C := by
    intro z zc
    change F (v (u z)) = _
    rw [uf _ (fun e => s.off e zc),vf _ (fun e => s.symm.off e zc)]
  obtain ⟨y,hy,e⟩ := zero G agree
  exfalso
  rcases hz _ e with eq|eq
  · have same : v (u i) = p := by rw [ui,vf _ (disjoint_left.mp s.dis a)]
    exact ni ((u.injective (v.injective (eq.trans same.symm))) ▸ hy)
  · have same : v (u w) = q := by rw [uf _ (disjoint_right.mp s.dis hw),vw]
    exact nw ((u.injective (v.injective (eq.trans same.symm))) ▸ hy)

private def weight (r : ℝ) (z : ℝ × ℝ) : ℝ := max (r - ‖z‖) 0
private def testFn (r : ℝ) (z : ℝ × ℝ) : ℂ :=
  ⟨1 - 2 * weight r z / r, weight r z * z.2⟩

private theorem continuous_testFn (r : ℝ) : Continuous (testFn r) := by
  have c : Continuous (weight r) := by unfold weight; fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.sub ((continuous_const.mul c).div_const r)).prodMk (c.mul continuous_snd))

private theorem testFn_out {z : ℝ × ℝ} {r : ℝ} (h : r ≤ ‖z‖) : testFn r z = 1 := by
  have e : weight r z = 0 := max_eq_right (sub_nonpos.mpr h)
  apply Complex.ext <;> simp [testFn,e]

private theorem testFn_zero {z : ℝ × ℝ} {r : ℝ} (pos : 0 < r) (e : testFn r z = 0) :
    z = (-r/2,0) ∨ z = (r/2,0) := by
  have less : ‖z‖ < r := lt_of_not_ge (fun h => one_ne_zero ((testFn_out h).symm.trans e))
  have w : weight r z = r - ‖z‖ := max_eq_left (sub_nonneg.mpr less.le)
  have m : weight r z * z.2 = 0 := congrArg Complex.im e
  have zz : z.2 = 0 := (mul_eq_zero.mp m).resolve_left (w.trans_ne (sub_pos.mpr less).ne')
  have a : 1 - 2 * weight r z / r = 0 := congrArg Complex.re e
  rw [w,Prod.norm_def,zz,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs] at a
  field_simp at a
  rcases le_total 0 z.1 with h|h
  · rw [abs_of_nonneg h] at a
    exact Or.inr (Prod.ext (show z.1 = r/2 by linarith) zz)
  · rw [abs_of_nonpos h] at a
    exact Or.inl (Prod.ext (show z.1 = -r/2 by linarith) zz)

omit [ChartedSpace Plane S] [T2Space S] in
private theorem chart_pair (s : Split C A B) {x : S} (hx : x ∈ C)
    (c : OpenPartialHomeomorph S (ℝ × ℝ)) (src : x ∈ c.source) (zero : c x = 0)
    {r : ℝ} (pos : 0 < r) (wt : ball 0 r ⊆ c.target)
    (core : ∀ z ∈ ball 0 r, c.symm z ∈ C ↔ z.1 = 0) :
    (c.symm (-r/2,0) ∈ A ∧ c.symm (r/2,0) ∈ B) ∨
    (c.symm (-r/2,0) ∈ B ∧ c.symm (r/2,0) ∈ A) := by
  let L := Ioo (-r) 0 ×ˢ Ioo (-r) r
  let R := Ioo 0 r ×ˢ Ioo (-r) r
  have m (z : ℝ × ℝ) : z ∈ ball 0 r ↔ z.1 ∈ Ioo (-r) r ∧ z.2 ∈ Ioo (-r) r := by
    simp only [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_lt,mem_Ioo]
  have n := neg_neg_of_pos pos
  have ll : L ⊆ ball 0 r :=
    fun z hz => (m z).mpr ⟨⟨hz.1.1,hz.1.2.trans pos⟩,hz.2⟩
  have rr : R ⊆ ball 0 r :=
    fun z hz => (m z).mpr ⟨⟨n.trans hz.1.1,hz.1.2⟩,hz.2⟩
  have eq : c.symm '' L ∪ c.symm '' R = c.symm '' ball 0 r \ C := by
    ext y
    constructor
    · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
      · exact ⟨mem_image_of_mem _ (ll hz),fun h => hz.1.2.ne ((core z (ll hz)).mp h)⟩
      · exact ⟨mem_image_of_mem _ (rr hz),fun h => hz.1.1.ne' ((core z (rr hz)).mp h)⟩
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      obtain ⟨⟨a,b⟩,d⟩ := (m z).mp hz
      rcases lt_or_gt_of_ne (mt (core z hz).mpr h) with l|g
      · exact Or.inl ⟨z,⟨⟨a,l⟩,d⟩,rfl⟩
      · exact Or.inr ⟨z,⟨⟨g,b⟩,d⟩,rfl⟩
  have conL := (isPreconnected_Ioo.prod isPreconnected_Ioo).image c.symm
    (c.continuousOn_symm.mono (ll.trans wt))
  have conR := (isPreconnected_Ioo.prod isPreconnected_Ioo).image c.symm
    (c.continuousOn_symm.mono (rr.trans wt))
  have near : c.symm '' ball 0 r ∈ 𝓝 x :=
    (c.symm.isOpen_image_of_subset_source isOpen_ball wt).mem_nhds
      ⟨c x,zero.symm ▸ mem_ball_self pos,c.left_inv src⟩
  have sep := s.match_sides conL conR (by rw [eq]; exact fun _ i => i.2) hx
    (by rw [eq,sdiff_eq,inter_comm]; exact inter_mem_nhdsWithin _ near)
  have lp : c.symm (-r/2,0) ∈ c.symm '' L :=
    mem_image_of_mem _ ⟨⟨by change -r < -r/2; linarith,by change -r/2 < 0; linarith⟩,⟨n,pos⟩⟩
  have rp : c.symm (r/2,0) ∈ c.symm '' R :=
    mem_image_of_mem _ ⟨⟨by change 0 < r/2; linarith,by change r/2 < r; linarith⟩,⟨n,pos⟩⟩
  exact sep.imp (fun e => ⟨e.1 lp,e.2 rp⟩) (fun e => ⟨e.1 lp,e.2 rp⟩)

omit [ChartedSpace Plane S] in
private theorem chart_test (c : OpenPartialHomeomorph S (ℝ × ℝ)) {r : ℝ} (pos : 0 < r)
    (ct : closedBall 0 r ⊆ c.target) :
    ∃ F : C(S,ℂ), (∀ z ∈ ball 0 r, F (c.symm z) = testFn r z) ∧
      (∀ y ∉ c.symm '' ball 0 r, F y = 1) ∧
      ∀ y, F y = 0 → y = c.symm (-r/2,0) ∨ y = c.symm (r/2,0) := by
  classical
  let f (y : S) := if y ∈ c.source then testFn r (c y) else 1
  have off (y : S) (n : y ∉ c.symm '' ball 0 r) : f y = 1 := by
    unfold f
    split
    · rename_i h
      exact testFn_out (le_of_not_gt (fun l => n ⟨c y,mem_ball_zero_iff.mpr l,c.left_inv h⟩))
    · rfl
  have cf : Continuous f := by
    have cl := ((isCompact_closedBall (0 : ℝ × ℝ) r).image_of_continuousOn
      (c.continuousOn_symm.mono ct)).isClosed
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ c.source
    · refine ((continuous_testFn r).continuousAt.comp (c.continuousAt hy)).congr ?_
      filter_upwards [c.open_source.mem_nhds hy] with z hz
      exact (ite_eq_left hz).symm
    have n : y ∉ c.symm '' closedBall 0 r := by
      rintro ⟨z,hz,rfl⟩
      exact hy (c.map_target (ct hz))
    refine (continuousAt_const (y:= (1:ℂ))).congr ?_
    filter_upwards [cl.isOpen_compl.mem_nhds n] with z hz
    exact (off z (fun m => hz (image_mono ball_subset_closedBall m))).symm
  have val (z) (hz : z ∈ ball 0 r) : f (c.symm z) = testFn r z := by
    have t := ct (ball_subset_closedBall hz)
    unfold f
    rw [ite_eq_left (c.map_target t),c.right_inv t]
  refine ⟨⟨f,cf⟩,val,off,fun y e => ?_⟩
  obtain ⟨z,hz,rfl⟩ : y ∈ c.symm '' ball 0 r :=
    Classical.byContradiction fun n => one_ne_zero ((off y n).symm.trans e)
  exact (testFn_zero pos ((val z hz).symm.trans e)).imp (congrArg c.symm) (congrArg c.symm)


omit [ChartedSpace Plane S] [T2Space S] in
private theorem chart_crossing {x : S} (c : OpenPartialHomeomorph S (ℝ × ℝ))
    (src : x ∈ c.source) (zero : c x = 0) {r : ℝ} (pos : 0 < r)
    (wt : ball 0 r ⊆ c.target) (core : ∀ z ∈ ball 0 r, c.symm z ∈ C ↔ z.1 = 0)
    (F : S → ℂ) (val : ∀ z ∈ ball 0 r, F (c.symm z) = testFn r z)
    (off : ∀ y ∉ c.symm '' ball 0 r, F y = 1) :
    Crossing C x F := by
  have cx : c.symm 0 = x := by rw [← zero,c.left_inv src]
  have w {z : ℝ × ℝ} (hz : z ∈ ball 0 r) : 0 < weight r z :=
    lt_of_lt_of_le (sub_pos.mpr (mem_ball_zero_iff.mp hz)) (le_max_left _ _)
  refine ⟨?_,?_,?_⟩
  · rw [← cx,val _ (mem_ball_self pos)]
    have w0 : weight r 0 = r := by simp [weight,pos.le]
    apply Complex.ext
    · change 1 - 2 * weight r 0 / r = (-1:ℂ).re
      rw [w0,Complex.neg_re,Complex.one_re,mul_div_cancel_right₀ _ pos.ne']
      norm_num
    · simp [testFn]
  · intro y yc ne
    by_cases m : y ∈ c.symm '' ball 0 r
    · obtain ⟨z,hz,rfl⟩ := m
      rw [val z hz]
      have a := (core z hz).mp yc
      have b : z.2 ≠ 0 := fun e => ne ((congrArg c.symm (show z = 0 from Prod.ext a e)).trans cx)
      exact Or.inr (mul_ne_zero (w hz).ne' b)
    rw [off y m]
    exact Or.inl (by simp)
  · intro U h
    have nu : c.symm ⁻¹' U ∈ 𝓝 (0 : ℝ × ℝ) :=
      (c.continuousAt_symm (wt (mem_ball_self pos))).preimage_mem_nhds (by rwa [cx])
    have n := inter_mem (ball_mem_nhds (0:ℝ × ℝ) pos) nu
    have line : Continuous fun t : ℝ => ((0:ℝ),t) := continuous_const.prodMk continuous_id
    obtain ⟨a,b,⟨an,bp⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((line.continuousAt (x:=0)).preimage_mem_nhds n)
    obtain ⟨d,dp,db⟩ := exists_between bp
    obtain ⟨e,ae,en⟩ := exists_between an
    obtain ⟨hd,ud⟩ := sub (show d ∈ Ioo a b from ⟨an.trans dp,db⟩)
    obtain ⟨he,ue⟩ := sub (show e ∈ Ioo a b from ⟨ae,en.trans bp⟩)
    refine ⟨⟨c.symm (0,d),⟨(core _ hd).mpr rfl,ud⟩,?_⟩,
      ⟨c.symm (0,e),⟨(core _ he).mpr rfl,ue⟩,?_⟩⟩
    · rw [val _ hd]
      exact mul_pos (w hd) dp
    · rw [val _ he]
      exact mul_neg_of_pos_of_neg (w he) en

/-- One complementary component of a Jordan curve on a simply connected
surface has compact closure. No global collar is needed. -/
theorem compact_jordan [SimplyConnectedSpace S] (j : Jordan C) :
    ∃ U : Set S, Region U ∧ IsCompact (closure U) ∧ frontier U = C := by
  obtain ⟨A,B,s,ca,cb⟩ := split_of_sep j.sides j (jordan_separates j j.sides)
  obtain ⟨x,hx⟩ := j.con.nonempty
  obtain ⟨c,src,zero,near⟩ := local_jordan_chart j hx
  change c x = 0 at zero
  have t : (0:ℝ × ℝ) ∈ c.target := zero ▸ c.map_source src
  have cx : c.symm 0 = x := by rw [← zero,c.left_inv src]
  have pre : c.symm ⁻¹' {y | y ∈ C ↔ (c y).1 = 0} ∈ 𝓝 (0 : ℝ × ℝ) :=
    (c.continuousAt_symm t).preimage_mem_nhds (by rw [cx]; exact near)
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds t) pre)
  have ct : closedBall 0 r ⊆ c.target := sub.trans inter_subset_left
  have wt : ball 0 r ⊆ c.target := ball_subset_closedBall.trans ct
  have core (z) (hz : z ∈ ball 0 r) : c.symm z ∈ C ↔ z.1 = 0 := by
    have eq : c.symm z ∈ C ↔ (c (c.symm z)).1 = 0 := (sub (ball_subset_closedBall hz)).2
    rwa [c.right_inv (wt hz)] at eq
  obtain ⟨F,val,off,hz⟩ := chart_test c pos ct
  have h := chart_crossing c src zero pos wt core F val off
  have alt : IsCompact (closure A) ∨ IsCompact (closure B) := by
    rcases chart_pair s hx c src zero pos wt core with ⟨a,b⟩|⟨a,b⟩
    · exact h.compact_side j hx s ca cb a b hz
    · exact (h.compact_side j hx s.symm cb ca a b hz).symm
  exact alt.elim (fun k => ⟨A,s.region ca cb j,k,s.fa⟩)
    (fun k => ⟨B,s.symm.region cb ca j,k,s.fb⟩)

end Surface.Epstein
end

