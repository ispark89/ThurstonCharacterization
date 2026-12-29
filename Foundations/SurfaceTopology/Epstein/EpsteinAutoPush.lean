/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoTube

/-!
# Pushing one side in a Jordan chart

Translate parallel to the first coordinate by a bump of Lipschitz
constant one half. Its graph over the core is the top of the patch.
-/
@[expose] public section
open Set Filter Function Topology Surface Thurston Metric
noncomputable section
namespace Surface.Epstein
open Surface.Curves

namespace ChartPush
abbrev P := ℝ × ℝ

def bump (r : ℝ) (z : P) : ℝ := max ((r - ‖z‖)/2) 0

theorem bump_pos {r : ℝ} {z : P} (hz : z ∈ ball 0 r) : 0 < bump r z :=
  lt_of_lt_of_le (half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz))) (le_max_left _ _)

theorem bump_zero {r : ℝ} {z : P} (hz : z ∉ ball 0 r) : bump r z = 0 := by
  rw [mem_ball_zero_iff,not_lt] at hz
  exact max_eq_right (by linarith)

theorem increase {r : ℝ} {z u : P} (h : z.2 = u.2) (lt : u.1 < z.1) :
    u.1 + bump r u < z.1 + bump r z := by
  have nd : ‖z - u‖ = z.1 - u.1 := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,h,sub_self,norm_zero,
      max_eq_left (norm_nonneg _),Real.norm_eq_abs,abs_of_pos (sub_pos.mpr lt)]
  have bd := (abs_le.mp (abs_norm_sub_norm_le z u)).2
  rw [nd] at bd
  unfold bump
  rcases max_choice ((r - ‖u‖)/2) 0 with m|m
  · rw [m]
    linarith [le_max_left ((r - ‖z‖)/2) 0]
  · rw [m]
    linarith [le_max_right ((r - ‖z‖)/2) 0]

def shift (r : ℝ) (z : P) (t : ℝ) : P :=
  (z.1 + min (max 0 t) (bump r z),z.2)

theorem shift_inside {r : ℝ} {z : P} (hz : z ∈ ball 0 r) (t : ℝ) :
    shift r z t ∈ ball 0 r := by
  have p := mem_ball_zero_iff.mp hz
  have m : bump r z = (r-‖z‖)/2 := max_eq_left (half_pos (sub_pos.mpr p)).le
  have q : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have s : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have b := abs_le.mp (show |z.1| ≤ ‖z‖ by rwa [← Real.norm_eq_abs])
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
  refine ⟨?_,s.trans_lt p⟩
  change ‖z.1 + min (max 0 t) (bump r z)‖ < r
  rw [Real.norm_eq_abs,abs_lt]
  have d := min_le_right (max 0 t) (bump r z)
  have e := le_min (le_max_left (0:ℝ) t) (bump_pos hz).le
  constructor <;> linarith

theorem still {r : ℝ} {z : P} (hz : z ∉ ball 0 r) (t : ℝ) : shift r z t = z := by
  simp [shift,bump_zero hz]

theorem shift_top {r : ℝ} (z : P) (h : 0 ≤ r) :
    shift r z r = (z.1 + bump r z,z.2) := by
  have less : bump r z ≤ r := max_le (by linarith [norm_nonneg z]) h
  rw [shift,max_eq_right h,min_eq_right less]

theorem shift_at {r : ℝ} {z : P} {t : ℝ} (h : t ∈ Icc 0 (bump r z)) :
    shift r z t = (z.1 + t,z.2) := by
  rw [shift,max_eq_right h.1,min_eq_left h.2]

variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem motion (c : OpenPartialHomeomorph S P) (r : ℝ)
    (ct : closedBall 0 r ⊆ c.target) :
    ∃ (w : S → ℝ) (F : S × ℝ → S), Continuous w ∧ Continuous F ∧
      (∀ z ∈ ball 0 r, w (c.symm z) = bump r z ∧
        ∀ t : ℝ, F (c.symm z,t) = c.symm (shift r z t)) ∧
      (∀ y ∉ c.symm '' ball 0 r, w y = 0 ∧ ∀ t, F (y,t) = y) := by
  classical
  let w (x : S) := if x ∈ c.source then bump r (c x) else 0
  let F (a : S × ℝ) := if a.1 ∈ c.source then c.symm (shift r (c a.1) a.2) else a.1
  have out (y) (n : y ∉ c.symm '' ball 0 r) : w y = 0 ∧ ∀ t, F (y,t) = y := by
    by_cases h : y ∈ c.source
    · have z : c y ∉ ball 0 r := fun l => n ⟨c y,l,c.left_inv h⟩
      exact ⟨(ite_eq_left h).trans (bump_zero z),fun t =>
        (ite_eq_left h).trans ((congrArg c.symm (still z t)).trans (c.left_inv h))⟩
    · exact ⟨ite_eq_right h,fun _ => ite_eq_right h⟩
  have off {y : S} (m : y ∉ c.source) : (c.symm '' ball 0 r)ᶜ ∈ 𝓝 y := by
    have cl := ((isCompact_closedBall (0:P) r).image_of_continuousOn
      (c.continuousOn_symm.mono ct)).isClosed
    refine mem_of_superset (cl.isOpen_compl.mem_nhds ?_)
      (compl_subset_compl.mpr (image_mono ball_subset_closedBall))
    rintro ⟨z,hz,rfl⟩
    exact m (c.map_target (ct hz))
  refine ⟨w,F,continuous_iff_continuousAt.mpr ?_,continuous_iff_continuousAt.mpr ?_,?_,out⟩
  · intro y
    by_cases h : y ∈ c.source
    · have b : Continuous (bump r) := by unfold bump; fun_prop
      refine (b.continuousAt.comp (c.continuousAt h)).congr ?_
      filter_upwards [c.open_source.mem_nhds h] with z hz
      exact (ite_eq_left hz).symm
    · refine (continuousAt_const (y:=(0:ℝ))).congr ?_
      filter_upwards [off h] with z hz
      exact (out _ hz).1.symm
  · rintro ⟨y,t⟩
    by_cases h : y ∈ c.source
    · have zt : shift r (c y) t ∈ c.target := by
        by_cases b : c y ∈ ball 0 r
        · exact ct (ball_subset_closedBall (shift_inside b t))
        rw [still b]
        exact c.map_source h
      have v : Continuous (fun p : P × ℝ => shift r p.1 p.2) := by unfold shift bump; fun_prop
      have at' : ContinuousAt (fun p : S × ℝ => (c p.1,p.2)) (y,t) :=
        ((c.continuousAt h).comp continuousAt_fst).prodMk_nhds continuousAt_snd
      have q : ContinuousAt (fun p : S × ℝ => c.symm (shift r (c p.1) p.2)) (y,t) :=
        (c.continuousAt_symm zt).comp (f := fun p : S × ℝ => shift r (c p.1) p.2)
          (v.continuousAt.comp at')
      refine q.congr ?_
      filter_upwards [(c.open_source.preimage continuous_fst).mem_nhds
        (show (y,t) ∈ Prod.fst ⁻¹' c.source from h)] with p hp
      exact (ite_eq_left (show p.1 ∈ c.source from hp)).symm
    · refine (continuousAt_fst (p:=(y,t))).congr ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds (off h)] with p hp
      exact ((out _ hp).2 _).symm
  · intro z hz
    have q := ct (ball_subset_closedBall hz)
    simp [w,F,c.map_target q,c.right_inv q]

end ChartPush
open ChartPush

variable {S : Type} [TopologicalSpace S] [T2Space S] {C A : Set S}

theorem chart_push_closed (c : OpenPartialHomeomorph S (ℝ × ℝ)) (x : C)
    (src : x.val ∈ c.source) (zero : c x.val = 0)
    (core : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), (c.symm z ∈ C ↔ z.1 = 0) ∧
      (c.symm z ∈ A ↔ 0 < z.1)) : ∃ p : Patch C A, 0 < p.w x ∧ IsClosed (range p.j) := by
  have t : (0:P) ∈ c.target := zero ▸ c.map_source src
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds t) core)
  have ct : closedBall 0 r ⊆ c.target := sub.trans inter_subset_left
  have h {z : P} (hz : z ∈ ball 0 r) :
      (c.symm z ∈ C ↔ z.1 = 0) ∧ (c.symm z ∈ A ↔ 0 < z.1) :=
    (sub (ball_subset_closedBall hz)).2
  obtain ⟨w,F,cw,cf,inb,out⟩ := motion c r ct
  let O := c.symm '' ball 0 r
  have inside (y : S) (s : ℝ) : F (y,s) ∈ O ↔ y ∈ O := by
    by_cases m : y ∈ O
    · obtain ⟨z,hz,rfl⟩ := m
      rw [(inb z hz).2 s]
      exact iff_of_true (mem_image_of_mem _ (shift_inside hz _)) (mem_image_of_mem _ hz)
    rw [(out y m).2]
  have agree {z u : P} {a b : ℝ} (hz : z ∈ ball 0 r) (hu : u ∈ ball 0 r)
      (eq : F (c.symm z,a) = F (c.symm u,b)) : shift r z a = shift r u b := by
    rw [(inb z hz).2,(inb u hu).2] at eq
    exact c.symm.injOn (ct (ball_subset_closedBall (shift_inside hz _)))
      (ct (ball_subset_closedBall (shift_inside hu _))) eq
  have nn (p : S) : 0 ≤ w p := by
    by_cases m : p ∈ O
    · obtain ⟨z,hz,rfl⟩ := m
      rw [(inb z hz).1]; exact (bump_pos hz).le
    rw [(out p m).1]
  have ij : Injective (fun p => F (p,r)) := by
    intro p q eq
    have same : p ∈ O ↔ q ∈ O := (inside p r).symm.trans
      ((iff_of_eq (congrArg (· ∈ O) eq)).trans (inside q r))
    by_cases m : p ∈ O
    · obtain ⟨z,hz,rfl⟩ := m
      obtain ⟨u,hu,rfl⟩ := same.mp (mem_image_of_mem _ hz)
      have e := agree hz hu eq
      rw [shift_top _ pos.le,shift_top _ pos.le] at e
      have l : z.1 + bump r z = u.1 + bump r u := congrArg Prod.fst e
      have a : z.2 = u.2 := (Prod.mk.inj e).2
      rcases lt_trichotomy z.1 u.1 with s|s|s
      · exact ((increase (r:=r) a.symm s).ne l).elim
      · exact congrArg c.symm (Prod.ext s a)
      · exact ((increase (r:=r) a s).ne l.symm).elim
    exact ((out _ m).2 r).symm.trans (eq.trans ((out _ (mt same.mpr m)).2 r))
  let g (a : C × ℝ) : S := F (a.1.val,a.2)
  have cg : Continuous g :=
    cf.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have nn' (u : C) : 0 ≤ w u := nn _
  refine ⟨⟨⟨w ∘ Subtype.val,cw.comp continuous_subtypeVal,nn',g,cg,?_,?_,?_⟩,
    fun p => F (p,r),cf.comp (continuous_id.prodMk continuous_const),ij,?_,?_,?_⟩,?_,?_⟩
  · rintro ⟨p,hp⟩
    change F (p,0) = p
    by_cases m : p ∈ O
    · obtain ⟨z,hz,rfl⟩ := m
      rw [(inb z hz).2]
      simp [shift,min_eq_left (bump_pos hz).le]
    exact (out _ m).2 _
  · rintro ⟨p,hp⟩ a pa aw
    change a ≤ w p at aw
    change F (p,a) ∈ A
    by_cases m : p ∈ O
    · obtain ⟨z,hz,rfl⟩ := m
      rw [(inb z hz).2]
      rw [(inb z hz).1] at aw
      apply (h (shift_inside hz _)).2.mpr
      rw [shift_at (show a ∈ Icc 0 (bump r z) from ⟨pa.le,aw⟩)]
      exact add_pos_of_nonneg_of_pos (((h hz).1.mp hp).ge) pa
    exact (pa.not_ge (aw.trans (out _ m).1.le)).elim
  · rintro ⟨p,hp⟩ a ⟨q,hq⟩ b ha hb eq
    change a ∈ Icc 0 (w p) at ha
    change b ∈ Icc 0 (w q) at hb
    change F (p,a) = F (q,b) at eq
    have same : p ∈ O ↔ q ∈ O := (inside p a).symm.trans
      ((iff_of_eq (congrArg (· ∈ O) eq)).trans (inside q b))
    by_cases m : p ∈ O
    · have mq := same.mp m
      obtain ⟨z,hz,rfl⟩ := m
      obtain ⟨u,hu,rfl⟩ := mq
      have e := agree hz hu eq
      rw [(inb z hz).1] at ha
      rw [(inb u hu).1] at hb
      have z0 := (h hz).1.mp hp
      have u0 := (h hu).1.mp hq
      rw [shift_at ha,shift_at hb,z0,u0,zero_add,zero_add] at e
      exact ⟨Subtype.ext (congrArg c.symm (Prod.ext (z0.trans u0.symm) ((Prod.mk.inj e).2))),
        congrArg Prod.fst e⟩
    have mq := mt same.mpr m
    rw [(out _ m).2,(out _ mq).2] at eq
    exact ⟨Subtype.ext eq,(le_antisymm (ha.2.trans (out _ m).1.le) ha.1).trans
      (le_antisymm (hb.2.trans (out _ mq).1.le) hb.1).symm⟩
  · intro p hp
    by_cases m : p ∈ O
    · obtain ⟨z,hz,rfl⟩ := m
      rw [(inb z hz).2]
      apply (h (shift_inside hz _)).2.mpr
      rw [shift_top _ pos.le]
      exact add_pos ((h hz).2.mp hp) (bump_pos hz)
    rwa [(out _ m).2]
  · rintro ⟨p,hp⟩
    change F (p,r) = F (p,w p)
    by_cases m : p ∈ O
    · obtain ⟨z,hz,rfl⟩ := m
      rw [(inb z hz).2,(inb z hz).2,(inb z hz).1,shift_top _ pos.le,
        shift_at (right_mem_Icc.mpr (bump_pos hz).le)]
    rw [(out _ m).2,(out _ m).2]
  · rintro ⟨p,hp⟩ a pa aw q hq eq
    change a < w p at aw
    change F (p,a) = F (q,r) at eq
    have m : p ∈ O := by
      by_contra n
      exact aw.not_ge ((out _ n).1.le.trans pa)
    have mq : q ∈ O := (inside _ _).mp (eq ▸ (inside p a).mpr m)
    obtain ⟨z,hz,rfl⟩ := m
    obtain ⟨u,hu,rfl⟩ := mq
    have z0 := (h hz).1.mp hp
    have u0 : 0 ≤ u.1 := hq.elim (fun q => ((h hu).1.mp q).ge) (fun q => ((h hu).2.mp q).le)
    have e := agree hz hu eq
    rw [(inb z hz).1] at aw
    rw [shift_at (show a ∈ Icc 0 (bump r z) from ⟨pa,aw.le⟩),shift_top _ pos.le] at e
    have l : z.1 + a = u.1 + bump r u := congrArg Prod.fst e
    have b : z.2 = u.2 := (Prod.mk.inj e).2
    rcases (z0.le.trans u0).eq_or_lt with s|s
    · rw [Prod.ext s b] at l aw
      exact aw.ne (add_left_cancel l)
    · exact (add_lt_add_right aw z.1).trans (increase b.symm s) |>.ne l
  · change 0 < w x.val
    have cx : c.symm 0 = x.val := by rw [← zero,c.left_inv src]
    rw [← cx,(inb _ (mem_ball_self pos)).1]
    exact bump_pos (mem_ball_self pos)
  · let j (y : S) := F (y,r)
    change IsClosed (range j)
    let K := c.symm '' closedBall 0 r
    have kc : IsCompact K :=
      (isCompact_closedBall (0:P) r).image_of_continuousOn (c.continuousOn_symm.mono ct)
    have op : IsOpen O :=
      c.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans ct)
    have sub : O ⊆ K := image_mono ball_subset_closedBall
    have cj : Continuous j := cf.comp (continuous_id.prodMk continuous_const)
    have eq : range j = j '' K ∪ Oᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨u,rfl⟩
        by_cases m : u ∈ O
        · exact Or.inl (mem_image_of_mem _ (sub m))
        exact Or.inr (mt (inside u r).mp m)
      exact union_subset (image_subset_range _ _) (fun y hy => ⟨y,(out y hy).2 r⟩)
    rw [eq]
    exact (kc.image cj).isClosed.union op.isClosed_compl

theorem chart_push (c : OpenPartialHomeomorph S (ℝ × ℝ)) (x : C)
    (src : x.val ∈ c.source) (zero : c x.val = 0)
    (core : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), (c.symm z ∈ C ↔ z.1 = 0) ∧
      (c.symm z ∈ A ↔ 0 < z.1)) : ∃ p : Patch C A, 0 < p.w x := by
  obtain ⟨p,h,_⟩ := chart_push_closed c x src zero core
  exact ⟨p,h⟩

end Surface.Epstein
end

#print axioms Surface.Epstein.chart_push
