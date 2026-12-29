/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.OpenMapping
public import Foundations.RiemannSurfaces.Perron.Develop
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Compactness.Lindelof
@[expose] public section

open InnerProductSpace Filter Topology Set Metric Complex
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def SimpleAt {Y : Type*} (f : X → Y) (x : X) := ∃ U ∈ 𝓝 x, InjOn f U

/-- Away from countably many branch values the singleton-fiber locus is both
open and closed. Openness of the map then excludes all multiple fibers. -/
theorem one_sheet {f : X → ℂ} (o : IsOpenMap f) (c : IsClosedMap f)
    (small : {x | ¬ SimpleAt f x}.Countable)
    {p : X} (sp : SimpleAt f p) (single : ∀ x, f x = f p → x = p) :
    Function.Bijective f := by
  have onto : Function.Surjective f := by
    have t : IsClopen (range f) := ⟨c.isClosed_range,o.isOpen_range⟩
    exact range_eq_univ.mp (t.eq_univ ⟨_,mem_range_self p⟩)
  let D := (f '' {x | ¬SimpleAt f x})ᶜ
  have con : IsPreconnected D :=
    ((small.image f).isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have de : Dense D := (small.image f).dense_compl ℝ
  let M := {y | ∃ x z, f x = y ∧ f z = y ∧ x ≠ z}
  have om : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x,z,a,b,n⟩
    obtain ⟨U,V,u,v,hx,hz,d⟩ := t2_separation n
    filter_upwards [(o U u).mem_nhds (show y ∈ f '' U from ⟨x,hx,a⟩),
      (o V v).mem_nhds (show y ∈ f '' V from ⟨z,hz,b⟩)] with t h k
    obtain ⟨w,hw,l⟩ := h
    obtain ⟨r,hr,m⟩ := k
    exact ⟨w,r,l,m,fun e => d.le_bot ⟨hw,e.symm ▸ hr⟩⟩
  have open_single (y) (hy : y ∈ D) (n : y ∉ M) : y ∈ interior Mᶜ := by
    obtain ⟨x,rfl⟩ := onto y
    have s : SimpleAt f x := by by_contra a; exact hy ⟨x,a,rfl⟩
    obtain ⟨U,u,j⟩ := s
    obtain ⟨V,t,v,hx⟩ := mem_nhds_iff.mp u
    apply mem_interior_iff_mem_nhds.mpr
    have a : f x ∉ f '' Vᶜ := by
      rintro ⟨z,hz,e⟩
      exact n ⟨z,x,e,rfl,fun h => hz (h.symm ▸ hx)⟩
    filter_upwards [(c _ v.isClosed_compl).isOpen_compl.mem_nhds a] with w hw
    have inside (z) (l : f z = w) : z ∈ U :=
      t (by by_contra r; exact hw ⟨z,r,l⟩)
    rintro ⟨z,r,b,k,l⟩
    exact l (j (inside z b) (inside r k) (b.trans k.symm))
  have pd : f p ∈ D := by
    rintro ⟨x,hx,h⟩
    exact hx ((single x h).symm ▸ sp)
  have pn : f p ∉ M := by
    rintro ⟨x,z,h,k,l⟩
    exact l ((single x h).trans (single z k).symm)
  refine ⟨?_,onto⟩
  intro x z eq
  by_contra n
  have non : M.Nonempty := ⟨_,x,z,rfl,eq.symm,n⟩
  have m := de.inter_open_nonempty M om non
  obtain ⟨w,_,a,b⟩ := con M (interior Mᶜ) om isOpen_interior
    (fun y hy => or_iff_not_imp_left.mpr (open_single y hy))
    (by rwa [inter_comm]) ⟨_,pd,open_single _ pd pn⟩
  exact (interior_subset b) a

variable [ChartedSpace ℂ X] {F : X → ℂ} {e : OpenPartialHomeomorph X ℂ}

omit [T2Space X] [ChartedSpace ℂ X] in
lemma simple_chart {x : X} (m : x ∈ e.source) (a : AnalyticAt ℂ (F ∘ e.symm) (e x))
    (n : deriv (F ∘ e.symm) (e x) ≠ 0) : SimpleAt F x := by
  have t := a.hasStrictDerivAt
  let J := t.localInverse _ _ _ n
  have q : ∀ᶠ y in 𝓝 x, J (F y) = e y := by
    filter_upwards [(e.continuousAt m).eventually (t.eventually_left_inverse n),
      e.open_source.mem_nhds m] with y h hy
    simpa only [J,Function.comp_apply,e.left_inv hy] using h
  refine ⟨_,inter_mem (e.open_source.mem_nhds m) q,?_⟩
  rintro y ⟨hy,b⟩ z ⟨hz,c⟩ l
  exact e.injOn hy hz ((show J (F y) = e y from b).symm.trans ((congrArg J l).trans c))

omit [T2Space X] in
lemma Hol.not_flat [PreconnectedSpace X] (d : Hol F univ) (n : ¬ ∀ x y, F x = F y)
    {x : X} (_he : e ∈ atlas ℂ X) (m : x ∈ e.source) :
    ¬ ∀ᶠ z in 𝓝 (e x), (F ∘ e.symm) z = (F ∘ e.symm) (e x) := by
  intro a
  let V := interior {y | F y = F x}
  have hx : x ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(e.continuousAt m).eventually a,e.open_source.mem_nhds m] with y h hy
    simpa only [Function.comp_apply,e.left_inv m,e.left_inv hy,mem_ofPred_eq] using h
  have op : IsClopen V := by
    refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
    intro y hy
    by_contra b
    let j := chartAt ℂ y
    have hj : y ∈ j.source := mem_chart_source ℂ y
    have an := d j (chart_mem_atlas ℂ y) (j y) (j.map_source hj) (mem_univ _)
    rcases an.eventually_eq_or_eventually_ne (analyticAt_const (v := F x)) with q|q
    · apply b
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(j.continuousAt hj).eventually q,j.open_source.mem_nhds hj] with z h hz
      simpa only [Function.comp_apply,j.left_inv hz,mem_ofPred_eq] using h
    rw [eventually_nhdsWithin_iff] at q
    obtain ⟨z,hz,h,qz⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
      ((j.open_source.eventually_mem hj).and ((j.continuousAt hj).eventually q))).exists
    have u : j z ≠ j y := fun eq => b ((j.injOn h hj eq) ▸ hz)
    have v := qz u
    rw [Function.comp_apply,j.left_inv h] at v
    exact v (interior_subset hz)
  have all (z) : F z = F x :=
    interior_subset (show z ∈ V by rw [op.eq_univ ⟨x,hx⟩]; trivial)
  exact n (fun z w => (all z).trans (all w).symm)

omit [T2Space X] in
lemma Hol.open_map [PreconnectedSpace X] (d : Hol F univ) (n : ¬ ∀ x y, F x = F y) :
    IsOpenMap F := by
  apply IsOpenMap.of_nhds_le
  intro x
  let j := chartAt ℂ x
  have h : x ∈ j.source := mem_chart_source ℂ x
  have m := j.map_source h
  have a := d j (chart_mem_atlas ℂ x) _ m (mem_univ _)
  have b := a.eventually_constant_or_nhds_le_map_nhds.resolve_left
    (d.not_flat n (chart_mem_atlas ℂ x) h)
  rw [Function.comp_apply,j.left_inv h,← Filter.map_map] at b
  exact b.trans (Filter.map_mono (by simpa only [Tendsto,j.left_inv h] using (j.symm.continuousAt m).tendsto))

omit [T2Space X] in
lemma Hol.exceptional [PreconnectedSpace X] [SecondCountableTopology X] (d : Hol F univ)
    (n : ¬ ∀ x y, F x = F y) : {x | ¬SimpleAt F x}.Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  let j := chartAt ℂ x
  have h : x ∈ j.source := mem_chart_source ℂ x
  have he : j ∈ atlas ℂ X := chart_mem_atlas ℂ x
  have a := d j he _ (j.map_source h) (mem_univ _)
  have v := a.deriv.eventually_eq_zero_or_eventually_ne_zero
  rcases v with q|q
  · obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (q.and a.eventually_analyticAt)
    apply (d.not_flat n he h).elim
    filter_upwards [ball_mem_nhds _ rp] with z hz
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht => (s ht).2.differentiableAt.differentiableWithinAt)
      (fun _ ht => (s ht).1) hz (mem_ball_self rp)
  rw [eventually_nhdsWithin_iff] at q
  obtain ⟨V,b,o,m⟩ := mem_nhds_iff.mp
    (inter_mem (j.open_source.mem_nhds h) ((j.continuousAt h).eventually q))
  refine ⟨V,o,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨m,hx⟩)⟩
  rintro y ⟨hy,k⟩
  have t := (b hy).1
  by_contra l
  exact k (simple_chart t (d j he _ (j.map_source t) (mem_univ _))
    ((b hy).2 (fun z => l (j.injOn t h z))))

abbrev DiskSpace := ↥(ball (0:ℂ) 1)

/-- Compact positive superlevel sets of the Green potential. -/
def VanishesAtEnds (G : X → ℝ) (p : X) : Prop :=
  ∀ a : ℝ, 0 < a → IsCompact {x | x = p ∨ a ≤ G x}

omit [ChartedSpace ℂ X] [T2Space X] in
lemma closed_in_disk {G : X → ℝ} {p : X} (k : VanishesAtEnds G p)
    {f : X → DiskSpace} (c : Continuous f)
    (v : ∀ x ≠ p, ‖(f x).val‖ = Real.exp (-G x)) : IsClosedMap f := by
  intro A ca
  apply isClosed_of_closure_subset
  intro y hy
  have b : ‖y.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using y.property
  obtain ⟨r,l,t⟩ := exists_between b
  have rp := (norm_nonneg _).trans_lt l
  let K := {x | x = p ∨ -Real.log r ≤ G x}
  have kp : IsCompact K := k _ (neg_pos.mpr (Real.log_neg rp t))
  have ci := ((kp.inter_right ca).image c).isClosed
  have a : y ∈ closure (f '' (K ∩ A)) := by
    apply mem_closure_iff_frequently.mpr
    have n : ∀ᶠ z : DiskSpace in 𝓝 y, ‖z.val‖ < r :=
      continuous_subtypeVal.norm.continuousAt.eventually (gt_mem_nhds l)
    apply ((mem_closure_iff_frequently.mp hy).and_eventually n).mono
    rintro _ ⟨⟨x,hx,rfl⟩,m⟩
    refine ⟨x,⟨or_iff_not_imp_left.mpr ?_,hx⟩,rfl⟩
    intro h
    rw [v x h,← Real.exp_log rp,Real.exp_lt_exp] at m
    linarith
  exact image_mono inter_subset_right (ci.closure_subset a)

lemma Hol.disk_bijective [PreconnectedSpace X] [SecondCountableTopology X]
    (d : Hol F univ) (b : ∀ x, F x ∈ ball (0:ℂ) 1)
    (c : IsClosedMap (codRestrict F _ b))
    {p : X} (n : ¬ ∀ x y, F x = F y) (a : SimpleAt F p)
    (z : ∀ x, F x = F p → x = p) : Function.Bijective (codRestrict F _ b) := by
  let H : ℂ ≃ₜ DiskSpace := Homeomorph.unitBall
  let f := codRestrict F _ b
  have l (x) (s : SimpleAt F x) : SimpleAt (H.symm ∘ f) x := by
    obtain ⟨U,u,j⟩ := s
    exact ⟨U,u,fun _ h _ k e => j h k (congrArg Subtype.val (H.symm.injective e))⟩
  have q := one_sheet (H.symm.isOpenMap.comp ((d.open_map n).codRestrict b))
    (H.symm.isClosedMap.comp c) ((d.exceptional n).mono (by intro x t h; exact t (l x h)))
    (l p a) (fun x e => z x (congrArg Subtype.val (H.symm.injective e)))
  refine ⟨fun _ _ h => q.1 (congrArg H.symm h),fun y => ?_⟩
  obtain ⟨x,h⟩ := q.2 (H.symm y)
  exact ⟨x,H.symm.injective h⟩

/-- Uniformization by a positive Green potential whose positive superlevel
sets, including the pole, are compact. -/
theorem green_disk [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] {R : ℝ} {G : X → ℝ}
    (he : e ∈ atlas ℂ X) (rp : 0 < R) (s : ball 0 R ⊆ e.target)
    (d : HarmonicOff G (e.symm 0)) (reg : HarmonicOnNhd ((G ∘ e.symm) + pole 0) (ball 0 R))
    (pos : ∀ x ≠ e.symm 0, 0 < G x) (k : VanishesAtEnds G (e.symm 0)) :
    ∃ f : X ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f (e.symm 0)).val = 0 ∧
      ‖deriv ((fun x => (f x).val) ∘ e.symm) 0‖ = Real.exp (-G (e.symm 0)) ∧
      ∀ x ≠ e.symm 0, ‖(f x).val‖ = Real.exp (-G x) := by
  obtain ⟨F,h,z,m,v⟩ := develop he rp s d reg
  have nd := norm_pos_iff.mp (show 0 < ‖deriv (F ∘ e.symm) 0‖ by rw [m]; exact Real.exp_pos _)
  have b (x) : F x ∈ ball (0:ℂ) 1 := by
    by_cases t : x = e.symm 0
    · simp [t,z]
    rw [mem_ball,dist_zero_right,v x t,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (pos _ t)
  have a : SimpleAt F (e.symm 0) := by
    have u := s (mem_ball_self rp)
    apply simple_chart (e.map_target u)
    · rw [e.right_inv u]
      exact h e he 0 u (mem_univ _)
    rwa [e.right_inv u]
  have n : ¬ ∀ x y, F x = F y := by
    intro t
    have e' : F ∘ e.symm = fun _ => (0:ℂ) := funext fun w => (t _ _).trans z
    rw [e',deriv_const'] at nd
    exact nd rfl
  have one (x) (l : F x = F (e.symm 0)) : x = e.symm 0 := by
    by_contra w
    have q := v x w
    rw [l,z,norm_zero] at q
    exact (Real.exp_pos _).ne q
  have cf := h.cont.codRestrict b
  have bij := h.disk_bijective b (closed_in_disk k cf v) n a one
  let f := (Equiv.ofBijective _ bij).toHomeomorphOfContinuousOpen cf ((h.open_map n).codRestrict b)
  exact ⟨f,h,z,m,v⟩
