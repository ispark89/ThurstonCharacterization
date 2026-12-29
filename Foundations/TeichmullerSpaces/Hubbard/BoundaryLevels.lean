/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Bilateral
public import Foundations.RiemannSurfaces.Flat.FlatPartition

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X} {H : ℝ}
open RiemannSurface.Flat.Mesh
namespace ReturnBox
variable (R : ReturnBox q J)

omit [T2Space X] in
theorem open_region : IsOpen R.region := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [← R.nat.map_nhds R.op (R.domain_sub hz),Filter.mem_map]
  exact mem_of_superset ((flowBox_open _ _).mem_nhds hz) (fun u hu => ⟨u,hu,rfl⟩)

theorem aligned : Aligned q id (frontier R.region) := by
  intro D f op cf nf z hz
  change NaturalDevelopment q D f at nf
  obtain ⟨U,ou,zu,ud,inj⟩ := nf.locally_injective q op hz
  obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp ou z zu
  let B := flowBox R.T R.H
  have be : B = box 0 R.T 0 R.H := by ext u; simp [B,flowBox,box,transverseRect,and_assoc]
  have bc : IsCompact (closure B) := by rw [be]; exact box_compact R.length R.height
  have bo : IsOpen B := flowBox_open _ _
  have cv : Convex ℝ B := by rw [be]; exact transverseRect_convex _ _ _ _
  let P (S : Set ℂ) := ∀ᶠ w in 𝓝 z, f w ∈ closure (R.f '' (B ∩ S)) →
    f w ∉ R.region → w.re = z.re ∨ w.im = z.im
  suffices P (closure B) by
    filter_upwards [this] with w hw h
    apply hw
    · simpa [inter_eq_left.mpr (subset_closure : B ⊆ closure B),B,region] using h.1
    · simpa [R.open_region.interior_eq] using h.2
  refine bc.induction_on (p := P) ?_ ?_ ?_ ?_
  · simp [P]
  · intro S T st ht
    filter_upwards [ht] with w hw hs
    exact hw (closure_mono (image_mono (inter_subset_inter_right _ st)) hs)
  · intro S T hs ht
    filter_upwards [hs,ht] with w a b h
    rw [inter_union_distrib_left,image_union,closure_union] at h
    exact h.elim a b
  intro u _
  let S := Metric.closedBall u (r/8)
  refine ⟨S,mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (by positivity)),?_⟩
  have cz := cf.continuousAt (op.mem_nhds hz)
  by_cases hit : f z ∈ closure (R.f '' (B ∩ S))
  case neg =>
    filter_upwards [cz (isClosed_closure.isOpen_compl.mem_nhds hit)] with w hw h
    exact (hw h).elim
  have near : f '' Metric.ball z (r/4) ∈ 𝓝 (f z) := by
    rw [← nf.map_nhds op hz,Filter.mem_map]
    exact mem_of_superset (Metric.ball_mem_nhds _ (by positivity)) (fun x hx => ⟨x,hx,rfl⟩)
  obtain ⟨_,⟨v,hv,rfl⟩,a,⟨ha,as'⟩,e⟩ := mem_closure_iff_nhds.mp hit _ near
  obtain ⟨s,ss,ev⟩ := R.nat.match_germs nf R.op op (R.domain_sub ha)
    (ud (ball (Metric.ball_subset_ball (by linarith : r/4 ≤ r) hv))) e
  let τ := fun x : ℂ => v+s*(x-a)
  have ct : Continuous τ := by unfold τ; fun_prop
  have sn : ‖s‖ = 1 := by rcases sq_eq_one_iff.mp ss with h|h <;> simp [h]
  have within (x : ℂ) (hx : x ∈ Metric.ball u (r/4)) : τ x ∈ U := by
    apply ball
    have d : dist (τ x) v = dist x a := by simp [τ,dist_eq_norm,sn]
    rw [Metric.mem_ball] at hx hv ⊢
    rw [Metric.mem_closedBall] at as'
    linarith [dist_triangle (τ x) v z,dist_triangle x u a,dist_comm a u]
  let V := B ∩ Metric.ball u (r/4)
  have vo : IsOpen V := bo.inter Metric.isOpen_ball
  have av : a ∈ V := ⟨ha,lt_of_le_of_lt as' (by linarith : r/8 < r/4)⟩
  have eq : EqOn R.f (f ∘ τ) V := holomorphic_eqOn_of_eventuallyEq vo
    (cv.inter (convex_ball _ _)).isPreconnected
    (R.nat.hol.mono (inter_subset_left.trans R.domain_sub))
    (nf.hol.comp (show MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) τ V from by
      intro x _
      exact (show DifferentiableAt ℂ τ x by unfold τ; fun_prop).mdifferentiableAt.mdifferentiableWithinAt)
      (fun x hx => ud (within x hx.2))) av ev
  let L := closure B ∩ S
  have lv (x : ℂ) (hx : x ∈ L) : τ x ∈ U :=
    within x (lt_of_le_of_lt hx.2 (by linarith : r/8 < r/4))
  have closed : IsClosed ((f ∘ τ) '' L) :=
    ((bc.inter_right Metric.isClosed_closedBall).image_of_continuousOn
      (cf.comp ct.continuousOn (fun x hx => ud (lv x hx)))).isClosed
  have sub : closure (R.f '' (B ∩ S)) ⊆ (f ∘ τ) '' L := by
    apply closure_minimal _ closed
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨subset_closure hx.1,hx.2⟩,(eq (show x ∈ V from
      ⟨hx.1,lt_of_le_of_lt hx.2 (by linarith : r/8 < r/4)⟩)).symm⟩
  obtain ⟨p,pl,ep⟩ := sub hit
  have tz : τ p = z := inj (lv p pl) zu ep
  let σ := fun w : ℂ => p+s*(w-z)
  have cs : Continuous σ := by unfold σ; fun_prop
  have sz : σ z = p := by simp [σ]
  have fixed (F : ℂ → ℝ) (co : Continuous F) (b : ℝ) :
      ∀ᶠ w in 𝓝 z, F (σ w) = b → F (σ w) = F p := by
    by_cases h : F p = b
    · exact Eventually.of_forall fun w e => e.trans h.symm
    filter_upwards [(co.comp cs).continuousAt.eventually_ne
      (show (F ∘ σ) z ≠ b by simp [sz,h])] with w hw e
    exact (hw e).elim
  filter_upwards [ou.mem_nhds zu,fixed re continuous_re 0,fixed re continuous_re R.T,
    fixed im continuous_im 0,fixed im continuous_im R.H] with w wu l r' b t hw miss
  obtain ⟨x,xl,ex⟩ := sub hw
  have tx : τ x = w := inj (lv x xl) wu ex
  have sx : σ w = x := by
    rw [← tx]; unfold σ; rw [← tz]; unfold τ
    linear_combination (x-p)*ss
  have edge : x ∈ frontier (box 0 R.T 0 R.H) := by
    rw [← be]
    refine ⟨xl.1,fun h => miss ⟨x,interior_subset h,?_⟩⟩
    exact (eq (show x ∈ V from ⟨interior_subset h,lt_of_le_of_lt xl.2
      (by linarith : r/8 < r/4)⟩)).trans ex
  rw [← sx] at edge
  have line : (σ w).re = p.re ∨ (σ w).im = p.im := by
    rcases box_edge R.length R.height edge with h|h|h|h
    · exact .inl (l h)
    · exact .inl (r' h)
    · exact .inr (b h)
    · exact .inr (t h)
  rcases sq_eq_one_iff.mp ss with h|h <;> rcases line with he|he
  · left; simp [σ,h] at he; linarith
  · right; simp [σ,h] at he; linarith
  · left; simp [σ,h] at he; linarith
  · right; simp [σ,h] at he; linarith
end ReturnBox

theorem BoxCover.aligned {W : Set X} (cover : BoxCover q J W) :
    Aligned q id (frontier (closure W)) := by
  obtain ⟨ι,fi,R,e⟩ := cover
  rw [e]
  intro D f op cf nf z hz
  have all : ∀ᶠ w in 𝓝 z, ∀ i, f w ∈ frontier (R i).region →
      w.re = z.re ∨ w.im = z.im :=
    eventually_all.mpr fun i => (R i).aligned op cf nf z hz
  filter_upwards [all] with w hw hit
  have h := frontier_closure_subset hit
  rw [frontier,closure_iUnion_of_finite] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
  exact hw i ⟨hi,fun x => h.2 (interior_mono (subset_iUnion _ i) x)⟩

/-- In a regular chart where the only section points are on the vertical
axis and all except possibly the central endpoint are interior, the
frontier is locally contained in a single horizontal line. -/
theorem BoxCover.endpoint_level {W : Set X} (cover : BoxCover q J W)
    (op : IsOpen D) (nf : NaturalDevelopment q D f) {z : ℂ} (hz : z ∈ D)
    (axis : ∀ᶠ w in 𝓝 z, w.re = z.re → w.im ≠ z.im →
      f w ∉ frontier (closure W)) :
    ∀ᶠ w in 𝓝 z, f w ∈ frontier (closure W) → w.im = z.im := by
  filter_upwards [cover.aligned op nf.hol.continuousOn nf z hz,axis] with w h k hit
  by_contra i
  exact k ((h hit).resolve_right i) i hit

theorem BoxCover.regular_level {W : Set X} (cover : BoxCover q J W)
    (op : IsOpen D) (nf : NaturalDevelopment q D f) {z : ℂ} (hz : z ∈ D)
    (cl : IsClosed J)
    (seam : ∀ᶠ w in 𝓝 z, f w ∈ J → w.im ≠ z.im → f w ∈ interior (closure W)) :
    ∀ᶠ w in 𝓝 z, f w ∈ frontier (closure W) → w.im = z.im := by
  have al := cover.aligned op nf.hol.continuousOn nf z hz
  apply cover.endpoint_level op nf hz
  filter_upwards [seam,op.eventually_mem hz,eventually_eventually_nhds.mpr al] with w sw wd aw wr wi hit
  have miss : f w ∉ J := fun h => hit.2 (sw h wi)
  have near := ((nf.hol.mdifferentiableAt (op.mem_nhds wd)).continuousAt)
    (cl.isOpen_compl.mem_nhds miss)
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp
    ((op.eventually_mem wd).and ((show ∀ᶠ u in 𝓝 w, f u ∉ J from near).and aw))
  let δ := r/4
  have dp : 0 < δ := by unfold δ; linarith
  let V := transverseRect (w.re-δ) (w.re+δ) (w.im-δ) (w.im+δ)
  have small (u : ℂ) (hu : u ∈ V) : dist u w < r := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
    rcases hu with ⟨l,h,b,t⟩
    have a : |u.re-w.re| < δ := abs_lt.mpr ⟨by linarith,by linarith⟩
    have i : |u.im-w.im| < δ := abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [sub_re,sub_im]
    unfold δ at *
    linarith
  have box : ∀ u ∈ V, u ∈ D ∧ f u ∉ J := fun u hu =>
    ⟨(ball (small u hu)).1,(ball (small u hu)).2.1⟩
  have wv : w ∈ V := ⟨by linarith,by linarith,by linarith,by linarith⟩
  let u := xy (w.re+δ/2) w.im
  have ur : u.re = w.re+δ/2 := by simp [u,xy]
  have ui : u.im = w.im := by simp [u,xy]
  have uv : u ∈ V := ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hu := cover.frontier_horizontal op nf box wv uv ui.symm hit
  rcases (ball (small u uv)).2.2 hu with h|h
  · linarith
  · exact wi (ui.symm.trans h)

/-- Every compact regular transversal meets the frontier only finitely often
if the section is interior apart from finitely many endpoint levels. -/
theorem BoxCover.finite_crossings {W : Set X} (cover : BoxCover q J W)
    (op : IsOpen D) (nf : NaturalDevelopment q D f) (cl : IsClosed J)
    {x a b : ℝ} (dom : ∀ t ∈ Icc a b, xy x t ∈ D)
    (seam : ∀ t ∈ Icc a b, ∀ᶠ w in 𝓝 (xy x t), f w ∈ J →
      w.im ≠ (xy x t).im → f w ∈ interior (closure W)) :
    {t ∈ Icc a b | f (xy x t) ∈ frontier (closure W)}.Finite := by
  let T := {t ∈ Icc a b | f (xy x t) ∈ frontier (closure W)}
  have ct : Continuous (xy x) := by unfold xy; fun_prop
  have localF (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ V ∈ 𝓝[Icc a b] t, (T ∩ V).Finite := by
    have ev := ct.continuousAt.eventually (cover.regular_level op nf (dom t ht) cl (seam t ht))
    refine ⟨_,mem_nhdsWithin_of_mem_nhds ev,(finite_singleton t).subset ?_⟩
    rintro u ⟨hu,h⟩
    have eq := h hu.2
    simpa [xy] using eq
  suffices (T ∩ Icc a b).Finite by
    exact this.subset (fun _ ht => ⟨ht,ht.1⟩)
  refine isCompact_Icc.induction_on (p := fun S => (T ∩ S).Finite) (by simp)
    (fun _ _ h k => k.subset (inter_subset_inter_right _ h)) ?_ localF
  intro S U hs hu
  rw [inter_union_distrib_left]
  exact hs.union hu


/-- A finite set of seam endpoints does not allow vertical frontier
segments. The central point itself may be an endpoint. -/
theorem BoxCover.level_of_finite_ends {W : Set X} (cover : BoxCover q J W)
    (op : IsOpen D) (nf : NaturalDevelopment q D f) {z : ℂ} (hz : z ∈ D)
    (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite) :
    ∀ᶠ w in 𝓝 z, f w ∈ frontier (closure W) → w.im = z.im := by
  apply cover.regular_level op nf hz cl
  obtain ⟨U,ou,zu,_,inj⟩ := nf.locally_injective q op hz
  have off := (ends.sdiff (t := {f z})).isClosed.isOpen_compl
  have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds hz)
  filter_upwards [ou.mem_nhds zu,ct (off.mem_nhds (by simp))] with w wu out j ne
  by_contra bad
  exact out ⟨⟨j,bad⟩,fun e => ne (congrArg Complex.im (inj wu zu e))⟩

/-- Saturation along regular horizontal plaques. A maximal regular
horizontal leaf satisfies this condition by continuation in every chart. -/
def HorizontalSaturated (q : QuadraticDifferential P) (L : Set X) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
    ∀ {z w : ℂ}, z.im = w.im → segment ℝ z w ⊆ D → f z ∈ L → f w ∈ L

/-- A boundary leaf can only accumulate outside itself at singularities.
This excludes recurrent nonclosed leaves in the regular frontier. -/
theorem BoxCover.leaf_accumulation {W L : Set X} (cover : BoxCover q J W)
    (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite)
    (bd : L ⊆ frontier (closure W)) (sat : HorizontalSaturated q L) :
    closure L \ L ⊆ singularSet q := by
  rintro p ⟨pc,pl⟩
  by_contra reg
  obtain ⟨U,V,φ,g,uo,vo,pu,v0,f0,g0,phiv,gu,li,ri,cφ,ng,loc⟩ :=
    regular_local_development reg
  obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp vo 0 v0
  have level := cover.level_of_finite_ends vo ng v0 cl ends
  have hit : g 0 ∈ closure L := by rwa [g0]
  have fr := mem_closure_iff_frequently.mp hit
  rw [← ng.map_nhds vo v0] at fr
  have freq : ∃ᶠ w in 𝓝 (0:ℂ), g w ∈ L := fr
  obtain ⟨w,wl,hw,wb⟩ := (freq.and_eventually (level.and
    (show ∀ᶠ w in 𝓝 (0:ℂ), w ∈ Metric.ball (0:ℂ) r from Metric.ball_mem_nhds _ rp))).exists
  have seg := (convex_ball (0:ℂ) r).segment_subset wb (Metric.mem_ball_self rp)
  have h := sat vo ng (hw (bd wl)) (seg.trans ball) wl
  exact pl (g0 ▸ h)

theorem BoxCover.compact_regular_leaf [CompactSpace X] {W L : Set X}
    (cover : BoxCover q J W) (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite)
    (bd : L ⊆ frontier (closure W)) (sat : HorizontalSaturated q L)
    (reg : Disjoint (closure L) (singularSet q)) : IsCompact L := by
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  intro x hx
  by_contra h
  exact disjoint_left.mp reg hx (cover.leaf_accumulation cl ends bd sat ⟨hx,h⟩)

theorem BoxCover.compact_leaf_with_ends [CompactSpace X] [ConnectedSpace X] {W L : Set X}
    (cover : BoxCover q J W) (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite)
    (bd : L ⊆ frontier (closure W)) (sat : HorizontalSaturated q L)
    (nz : ∃ x, x ∉ q.zeroLocus) :
    ∃ S : Set X, S.Finite ∧ S ⊆ singularSet q ∧ closure L = L ∪ S ∧ IsCompact (L ∪ S) := by
  have sub := cover.leaf_accumulation cl ends bd sat
  have eq : closure L = L ∪ (closure L \ L) := by
    have h : L ⊆ closure L := subset_closure
    grind
  exact ⟨_,(singularSet_finite nz).subset sub,sub,eq,eq ▸ isClosed_closure.isCompact⟩

end Teichmuller.Hubbard
