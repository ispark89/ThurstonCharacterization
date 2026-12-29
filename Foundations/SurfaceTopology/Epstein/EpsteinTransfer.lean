/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinExclusion
public import Foundations.SurfaceTopology.Epstein.EpsteinDescent
public import Foundations.SurfaceTopology.Bigon.SurfaceBaerParity

/-!
# From transverse representatives to the disjoint case

For a surface with a planar covering, a simple curve which does not
bound a disk has injective lifts. A bicollar of the fixed target rules
out a single crossing by a mod-two cocycle. Thus the bigon reduction
stops at a disjoint pair.
-/

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Covering Surface.Disk
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
open Transport ModTwo
variable {S : Type} [TopologicalSpace S] [T2Space S] {π : ℂ → S} {f g : ℝ → S}

/-- The normalized displacement of a fixed-point-free map would have a
global argument. On a preserved round circle it must point outward
somewhere, which is impossible. -/
theorem round_fixed_into_disk {d : ℂ → ℂ} (cd : Continuous d)
    (bd : MapsTo d (sphere 0 1) (closedBall 0 1)) : ∃ x, d x = x := by
  by_contra! no
  let w := fun z => d z - z
  have ne (z) : w z ≠ 0 := sub_ne_zero.mpr (no z)
  have cw : Continuous w := cd.sub continuous_id
  let u : C(ℂ,Circle) := ⟨phase ∘ w,continuous_iff_continuousAt.mpr (fun z =>
    (phase_cont (ne z)).comp cw.continuousAt)⟩
  obtain ⟨a,⟨_,ha⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    u 1 _ (Circle.exp_arg _)
  let F := fun t : ℝ => a (Circle.exp t) - t
  have cf : Continuous F := by unfold F; fun_prop
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (a 1) 0
  rw [zsmul_eq_mul,zero_add] at hm
  have hit : (m:ℝ)*(2*Real.pi) ∈ Icc (F (2*Real.pi)) (F 0) := by
    unfold F; rw [Circle.exp_two_pi,Circle.exp_zero,Circle.coe_one]; constructor <;> linarith [hm.1,hm.2]
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
    (mem_univ _) (mem_univ _) cf.continuousOn hit
  let z := (Circle.exp t : ℂ)
  have pos : 0 < ‖w z‖ := norm_pos_iff.mpr (ne _)
  have val : phase (w z) = Circle.exp t := by
    have e : Circle.exp (a z) = phase (w z) := congrFun ha z
    rw [← e,Circle.exp_eq_exp]
    exact ⟨m,by change a z - t = _ at ht; linarith⟩
  have disp := phase_formula (w z)
  rw [val] at disp
  have eq : d z = (↑(‖w z‖+1) : ℂ)*z := by
    rw [Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul]
    exact (sub_eq_iff_eq_add.mp (show d z - z = (‖w z‖ : ℂ)*z from disp.symm))
  have nz : ‖z‖ = 1 := Circle.norm_coe _
  have h := mem_closedBall_zero_iff.mp (bd (mem_sphere_zero_iff_norm.mpr nz))
  rw [eq,norm_mul,Complex.norm_of_nonneg (by positivity),nz,mul_one] at h
  linarith

theorem round_fixed {d : ℂ → ℂ} (cd : Continuous d)
    (bd : MapsTo d (sphere 0 1) (sphere 0 1)) : ∃ x, d x = x :=
  round_fixed_into_disk cd (fun _ h => sphere_subset_closedBall (bd h))

theorem jordan_fixed {C : Set ℂ} (hc : Nonempty (C ≃ₜ Circle))
    {d : ℂ → ℂ} (cd : Continuous d) (bd : MapsTo d C C) : ∃ x, d x = x := by
  obtain ⟨e,he⟩ := round_plane_jordan hc
  have safe : MapsTo (e ∘ d ∘ e.symm) (sphere 0 1) (sphere 0 1) := by
    rw [← he]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨d x,bd hx,by simp⟩
  obtain ⟨x,hx⟩ := round_fixed (e.continuous.comp (cd.comp e.symm.continuous)) safe
  exact ⟨e.symm x,e.injective (hx.trans (e.apply_symm_apply x).symm)⟩

section
variable {E : Type} [TopologicalSpace E] [T2Space E] {p : E → S}

omit [T2Space S] [T2Space E] in
private theorem period_of_hit (cov : IsCoveringMap p) (hg : Simple g)
    {w : ℝ → E} (cw : Continuous w) (pr : ∀ t, p (w t) = g t)
    {s t : ℝ} (eq : w s = w t) : ∃ n : ℤ, s = t + n ∧ Periodic w (n:ℝ) := by
  obtain ⟨n,hn⟩ := hg.inj s t ((pr s).symm.trans ((congrArg p eq).trans (pr t)))
  refine ⟨n,hn,congrFun (show w ∘ (fun r : ℝ => r + n) = w from ?_)⟩
  refine cov.eq_of_comp_eq (cw.comp (continuous_id.add continuous_const)) cw (funext fun r => ?_) t ?_
  · exact (pr _).trans ((by simpa using (hg.period.zsmul n) r : g (r+n) = g r).trans (pr r).symm)
  · change w (t+n) = w t
    rwa [← hn]

omit [T2Space S] in
theorem periodic_lift_circle (cov : IsCoveringMap p) (hg : Simple g)
    {w : ℝ → E} (cw : Continuous w) (pr : ∀ t, p (w t) = g t)
    (bad : ¬ Injective w) : Nonempty (range w ≃ₜ Circle) := by
  let H : AddSubgroup ℤ :=
    { carrier := {n | Periodic w (n:ℝ)}
      zero_mem' := by simp [Periodic]
      add_mem' := by
        intro n m hn hm
        change Periodic w ((n+m:ℤ):ℝ)
        rw [Int.cast_add]
        exact Periodic.add_period hn hm
      neg_mem' := by
        intro n hn
        change Periodic w ((-n:ℤ):ℝ)
        rw [Int.cast_neg]
        exact Periodic.neg hn }
  let := AddSubgroup.isAddCyclic H
  obtain ⟨a,ha⟩ := IsAddCyclic.exists_generator (α:=H)
  let m : ℝ := (a.val:ℝ)
  have hit (s t : ℝ) (eq : w s = w t) : ∃ k : ℤ, s = t + k*m := by
    obtain ⟨n,e,h⟩ := period_of_hit cov hg cw pr eq
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha ⟨n,h⟩)
    have val : k * a.val = n := by
      simpa [zsmul_eq_mul] using congrArg (Subtype.val : H → ℤ) hk
    exact ⟨k,by rw [e,← val,Int.cast_mul]⟩
  have nz : m ≠ 0 := by
    intro z
    apply bad
    intro s t e
    obtain ⟨k,h⟩ := hit s t e
    simpa [z] using h
  let v := fun t => w (t*m)
  have sv : Simple v := by
    refine ⟨cw.comp (continuous_id.mul continuous_const),?_,?_⟩
    · intro t
      unfold v
      rw [add_mul,one_mul]
      exact (show Periodic w m from a.property) _
    · intro s t e
      obtain ⟨k,h⟩ := hit (s*m) (t*m) e
      exact ⟨k,mul_right_cancel₀ nz (by rw [add_mul]; exact h)⟩
  have rg : range v = range w := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨t*m,rfl⟩
    · rintro ⟨t,rfl⟩; exact ⟨t/m,by simp [v,div_mul_cancel₀ _ nz]⟩
  rw [← rg]
  exact sv.circle

end

/-- A repeated point of a lift gives an invariant Jordan circle. Its
deck transformation has a fixed point, so the lift closes in one turn. -/
theorem essential_lifts (cov : IsCoveringMap π) (hg : Simple g)
    (essential : ¬ BoundsDisk (range g)) (w : ℝ → ℂ) (cw : Continuous w)
    (pr : ∀ t, π (w t) = g t) : Injective w := by
  by_contra bad
  have circle := periodic_lift_circle cov hg cw pr bad
  obtain ⟨d,over,step⟩ := periodic_lift_deck cov hg.period cw pr
  obtain ⟨x,fix⟩ := jordan_fixed circle d.continuous (by rintro _ ⟨t,rfl⟩; exact ⟨t+1,(step t).symm⟩)
  have per : Periodic w 1 := fun t => (step t).symm.trans (deck_eq_id_of_fixed cov d over fix _)
  have sw : Simple w := ⟨cw,per,fun s t e => hg.inj s t
    ((pr s).symm.trans ((congrArg π e).trans (pr t)))⟩
  have edge : InjOn π (range w) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    obtain ⟨n,hn⟩ := hg.inj s t ((pr s).symm.trans (e.trans (pr t)))
    rw [hn]; simpa using per.zsmul n t
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  obtain ⟨k,ki,kb,_⟩ := disk_in_patch (Homeomorph.Set.univ ℂ).symm sw (subset_univ _)
  have h := descend_disk cov sw edge ⟨k,ki,kb⟩
  rw [← range_comp,show π ∘ w = g from funext pr] at h
  exact essential h

/-- Restrict a crossing to an open neighborhood, adding its exterior
as an obstacle. This keeps the two local sides separated. -/
private theorem sign_hit (hf : Simple f) {G T U : Set S} (cross : CrossesLocally (range f) G)
    (op : IsOpen U) {t : ℝ} (hit : f t ∈ G) (inside : f t ∈ U)
    (hT : IsPreconnected T) (cl : f t ∈ closure T) (sub : T ⊆ U \ G)
    {h : S → ℝ} (ch : Continuous h) (pos : ∀ x ∈ T, 0 < h x)
    (nz : ∀ x ∈ U \ G, h x ≠ 0) (W : Set ℝ) (hw : W ∈ 𝓝 t) :
    ∃ s ∈ W, 0 < h (f s) := by
  let D := G ∪ Uᶜ
  have comp : Dᶜ = U \ G := by ext; simp [D,and_comm]
  have cr : CrossesLocally (range f ∩ U) D := by
    rintro x ⟨⟨xf,xu⟩,xd⟩
    obtain ⟨e,s,c,a,b⟩ := cross x ⟨xf,xd.resolve_right (not_not.mpr xu)⟩
    refine ⟨e,s,c,?_,?_⟩
    · filter_upwards [a,op.mem_nhds xu] with y hy m
      exact (and_iff_left m).trans hy
    · filter_upwards [b,op.mem_nhds xu] with y hy m
      exact (or_iff_left (not_not.mpr m)).trans hy
  obtain ⟨z,_,hz⟩ := mem_closure_iff.mp cl _ isOpen_univ (mem_univ _)
  have con : T ⊆ connectedComponentIn Dᶜ z := hT.subset_connectedComponentIn hz (by rwa [comp])
  have near := cr.approach (x:=f t) ⟨⟨mem_range_self t,inside⟩,Or.inl hit⟩ (closure_mono con cl)
  obtain ⟨B,bs,bo,bt⟩ := _root_.mem_nhds_iff.mp hw
  obtain ⟨V,vo,eq⟩ := isOpen_induced_iff.mp (hf.cover.isOpenMap _ bo)
  have fv : f t ∈ V := by
    change rangeFactorization f t ∈ Subtype.val ⁻¹' V
    rw [eq]; exact mem_image_of_mem _ bt
  obtain ⟨x,xv,⟨xf,_⟩,xc⟩ := mem_closure_iff.mp near _ vo fv
  have a : (⟨x,xf⟩ : range f) ∈ rangeFactorization f '' B := by rw [← eq]; exact xv
  obtain ⟨s,sb,se⟩ := a
  refine ⟨s,bs sb,?_⟩
  rw [show f s = x from congrArg Subtype.val se]
  by_contra! non
  obtain ⟨w,wm,we⟩ := isPreconnected_connectedComponentIn.intermediate_value xc (con hz)
    ch.continuousOn (show 0 ∈ Icc (h x) (h z) from ⟨non,(pos z hz).le⟩)
  exact nz _ (comp.subset (connectedComponentIn_subset _ _ wm)) we

variable [ChartedSpace Plane S]

/-- A collar supplies a circle-valued dual whose negative real level
is precisely the core and every transverse crossing changes sign. -/
theorem Cut.collar_dual (D : Cut S) (core : D.level mid = range g) (hf : Simple f)
    (cross : CrossesLocally (range f) (range g)) :
    ∃ u : C(S,Circle), fiber u = range g ∧ Straddles u f := by
  let w : C(I,Circle) := ⟨fun s => Circle.exp (2*Real.pi*s.val),by fun_prop⟩
  obtain ⟨u,ext,band⟩ := D.glue (ContinuousMap.const _ (1:Circle)) w
    (fun _ => by simp [w]) (fun _ => by simp [w,Circle.exp_two_pi])
  let h := fun x => (u x : ℂ).im
  have ch : Continuous h := Complex.continuous_im.comp (continuous_subtypeVal.comp u.continuous)
  have l : (0:I) < mid := by change (0:ℝ) < 1/2; norm_num
  have r : mid < (1:I) := by change (1:ℝ)/2 < 1; norm_num
  have low (z) (s : I) (a : s ∈ Ioo 0 mid) : 0 < h (D.b (z,s)) := by
    unfold h; rw [band]
    change 0 < (Circle.exp (2*Real.pi*s.val) : ℂ).im
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos a.1)
      (by nlinarith [Real.pi_pos,show s.val < 1/2 from a.2])
  have high (z) (s : I) (a : s ∈ Ioo mid 1) : h (D.b (z,s)) < 0 := by
    unfold h; rw [band]
    change (Circle.exp (2*Real.pi*s.val) : ℂ).im < 0
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    have sm := Real.sin_pos_of_pos_of_lt_pi (x:=2*Real.pi*s.val-Real.pi)
      (by nlinarith [Real.pi_pos,show 1/2 < s.val from a.1])
      (by nlinarith [Real.pi_pos,show s.val < 1 from a.2])
    rw [Real.sin_sub_pi] at sm; exact neg_pos.mp sm
  have nz (x) (hx : x ∈ D.extSetᶜ \ range g) : h x ≠ 0 := by
    have m : x ∈ range D.b := by by_contra n; exact hx.1 (Or.inl (Or.inl n))
    obtain ⟨⟨z,s⟩,rfl⟩ := m
    have a : s ≠ 0 := fun e => hx.1 ((D.at_end z s).mpr (Or.inl e))
    have b : s ≠ 1 := fun e => hx.1 ((D.at_end z s).mpr (Or.inr e))
    have c : s ≠ mid := fun e => hx.2 (core.subset ⟨z,congrArg D.b (Prod.ext rfl e.symm)⟩)
    rcases c.lt_or_gt with lt|lt
    · exact (low z s ⟨lt_of_le_of_ne (unitInterval.nonneg _) a.symm,lt⟩).ne'
    · exact (high z s ⟨lt,lt_of_le_of_ne (unitInterval.le_one _) b⟩).ne
  have eq : fiber u = range g := by
    ext x
    constructor
    · intro hit
      change u x = Circle.exp Real.pi at hit
      have c : (u x : ℂ) = -1 := by rw [hit,Circle.coe_exp,Complex.exp_pi_mul_I]
      have a : x ∈ D.extSetᶜ := by
        intro k
        rw [show u x = 1 from ext ⟨x,k⟩,Circle.coe_one] at c
        norm_num at c
      by_contra off
      exact nz x ⟨a,off⟩ (by simp [h,c])
    · rw [← core]
      rintro ⟨z,rfl⟩
      change u (D.b (z,mid)) = Circle.exp Real.pi
      rw [band]; exact congrArg Circle.exp (show 2*Real.pi*(1/2) = Real.pi by ring)
  refine ⟨u,eq,?_⟩
  intro t hit W hw
  rw [eq] at hit
  obtain ⟨z,hz⟩ := core.symm.subset hit
  change D.b (z,mid) = f t at hz
  have off : f t ∈ D.extSetᶜ := by
    rw [← hz]; exact fun m => (D.at_end z mid).mp m |>.elim l.ne' r.ne
  let b := fun s : I => D.b (z,s)
  have cb : Continuous b := D.b.continuous.comp (continuous_const.prodMk continuous_id)
  have sub (s : I) (a : 0 < s) (c : s < 1) (n : s ≠ mid) : b s ∈ D.extSetᶜ \ range g := by
    refine ⟨fun m => (D.at_end z s).mp m |>.elim a.ne' c.ne,?_⟩
    intro m
    obtain ⟨w,e⟩ := core.symm.subset m
    exact n (congrArg Prod.snd (D.inj e).symm)
  have cl {a d : I} (lt : a < d) (m : mid ∈ Icc a d) : f t ∈ closure (b '' Ioo a d) :=
    image_closure_subset_closure_image cb ⟨mid,by rw [closure_Ioo lt.ne]; exact m,hz⟩
  have op := D.closed_ext.isOpen_compl
  constructor
  · obtain ⟨s,sm,p⟩ := sign_hit hf cross op hit off
      (isPreconnected_Ioo.image b cb.continuousOn) (cl r ⟨le_rfl,r.le⟩)
      (by rintro _ ⟨s,hs,rfl⟩; exact sub s (l.trans hs.1) hs.2 hs.1.ne')
      ch.neg (by rintro _ ⟨s,hs,rfl⟩; exact neg_pos.mpr (high z s hs))
      (fun x hx => neg_ne_zero.mpr (nz x hx)) W hw
    exact ⟨s,sm,neg_pos.mp p⟩
  · exact sign_hit hf cross op hit off
      (isPreconnected_Ioo.image b cb.continuousOn) (cl l ⟨l.le,le_rfl⟩)
      (by rintro _ ⟨s,hs,rfl⟩; exact sub s hs.1 (hs.2.trans r) hs.2.ne)
      ch (by rintro _ ⟨s,hs,rfl⟩; exact low z s hs) nz W hw

/-- The mod-two self-intersection of a two-sided curve is zero. The
second representative is fixed, and no separation assumption is needed. -/
theorem even_crossings (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (collar : Bicollar (range g)) (cross : CrossesLocally (range f) (range g)) :
    Even (range f ∩ range g).ncard := by
  obtain ⟨D,core,_⟩ := Cut.exists_avoiding collar isClosed_empty (disjoint_empty _)
  obtain ⟨w,level,r⟩ := D.collar_dual core hf cross
  have ex : ∃ s, f s ∉ range g := by
    by_contra! all
    have sub : range f ⊆ range g := by rintro _ ⟨s,rfl⟩; exact all s
    have sm := (isPreconnected_range hf.cont).isDiscrete_iff_subsingleton.mp
      (cross.discrete.mono (subset_inter Subset.rfl sub))
    obtain ⟨n,e⟩ := hf.inj 0 (1/2) (sm (mem_range_self _) (mem_range_self _))
    have a : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have b : n < 0 := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
    omega
  obtain ⟨s,ns⟩ := ex
  let a (t) := f (s+t)
  have sa : Simple a := by
    refine ⟨hf.cont.comp (continuous_const.add continuous_id),?_,?_⟩
    · intro t; unfold a; rw [← add_assoc,hf.period]
    · intro x y h
      obtain ⟨n,e⟩ := hf.inj _ _ h
      exact ⟨n,by linarith⟩
  have img : range a = range f := by
    ext y
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨s+t,rfl⟩,by rintro ⟨t,rfl⟩; exact ⟨t-s,by simp [a]⟩⟩
  have ra : Straddles w a := by
    intro t h W hw
    have m : (fun z => z-s) ⁻¹' W ∈ 𝓝 (s+t) := by
      apply (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      simpa using hw
    obtain ⟨⟨x,hx,l⟩,⟨y,hy,k⟩⟩ := r (s+t) h _ m
    exact ⟨⟨x-s,hx,by simpa [a] using l⟩,⟨y-s,hy,by simpa [a] using k⟩⟩
  have fin := cross.finite (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace)
    (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace)
  have val := count w sa (regular_of_straddles w sa.cont ra) (by simpa [a,level] using ns)
    (by rwa [img,level])
  have zero : (pullback w).eval (loop g) = 0 := by
    have c (t : I) : w (loop g t) = Circle.exp Real.pi :=
      level.symm.subset (mem_range_self t.val)
    change (index w (loop g) : ZMod 2) = _
    rw [index_eq w (p:=loop g) (ContinuousMap.const _ Real.pi)
      (fun t => (c t).symm) 0 (by simp [angle,c]),Int.cast_zero]
  rw [img,level] at val
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,← val]
  exact (shift_eval (pullback w) hf s).trans ((invariant (pullback w) hg free).trans zero)

/-- The bigon criterion for two-sided, freely homotopic, essential
simple closed curves with a planar universal cover. -/
theorem transverse_bigon (cov : IsCoveringMap π) (surj : Surjective π)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (essential : ¬ BoundsDisk (range g)) (collar : Bicollar (range g))
    (cross : CrossesLocally (range f) (range g)) (meet : (range f ∩ range g).Nonempty) :
    Nonempty (EmbeddedBigon (∅ : Set S) (range f) (range g)) := by
  refine free.planar_embedded_bigon cov surj hf hg cross (essential_lifts cov hg essential) ?_
  obtain ⟨k,hk⟩ := even_crossings hf hg free collar cross
  have fin := cross.finite (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace)
    (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace)
  have pos := (Set.ncard_pos fin).mpr meet
  obtain ⟨a,b,ha,hb,ne⟩ := (one_lt_ncard_iff fin).mp (by omega)
  exact ⟨a,ha,b,hb,ne⟩

theorem transverse_disjoint (cov : IsCoveringMap π) (surj : Surjective π)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (essential : ¬ BoundsDisk (range g)) (collar : Bicollar (range g))
    (cross : CrossesLocally (range f) (range g)) :
    ∃ u : ℝ → S, Simple u ∧ Free ∅ u g ∧ CurveIsotopic ∅ (range f) (range u) ∧
      Disjoint (range u) (range g) :=
  free.disjoint_of_even_planar cov surj hf hg cross (essential_lifts cov hg essential)
    (even_crossings hf hg free collar cross)

/-- Only the disjoint case remains. There is no compactness hypothesis
on the surface and no assumption about bigons, parity or lifted curves. -/
theorem transverse_isotopy (cov : IsCoveringMap π) (surj : Surjective π)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (essential : ¬ BoundsDisk (range g)) (collar : Bicollar (range g))
    (cross : CrossesLocally (range f) (range g))
    (ann : ∀ u : ℝ → S, Simple u → Free ∅ u g → CurveIsotopic ∅ (range f) (range u) →
      Disjoint (range u) (range g) → Cut.Exact u g) :
    CurveIsotopic ∅ (range f) (range g) := by
  obtain ⟨u,hu,h,i,d⟩ := transverse_disjoint cov surj hf hg free essential collar cross
  obtain ⟨A,e,l,r⟩ := ann u hu h i d
  have a := surface_annulus_boundary_isotopic_general e isClosed_empty (disjoint_empty _)
  rw [l,r] at a
  exact i.trans a.symm

end Surface.Epstein
end
open Surface.Epstein
#print axioms round_fixed
#print axioms essential_lifts
#print axioms Cut.collar_dual
#print axioms even_crossings
#print axioms transverse_bigon
#print axioms transverse_disjoint
#print axioms transverse_isotopy
