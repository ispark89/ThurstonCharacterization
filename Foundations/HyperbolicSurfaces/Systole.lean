/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.GeodesicModels

@[expose] public section
open HyperbolicSurface.Representatives Teichmuller.Extremal
/-! # A positive systolic bound on any hyperbolic surface of finite type

Local injectivity controls the lengths of geodesics traversing a compact
subset of the unmarked surface. A geodesic entering a small puncture
neighborhood has to leave it, by the cyclic strip height obstruction.
Its passage through the compact frontier therefore gives a bound as well.
-/
open Surface Thurston Set Function Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open Collar Collar.Polar

private theorem local_period {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (C : Cover X) (p : X) :
    ∃ V ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∀ g : ClosedGeodesic C,
      ∀ t, g.path t ∈ V → ε ≤ g.length := by
  obtain ⟨a,ha,rfl⟩ := C.onto p
  let A : ↥halfPlane := ⟨a,ha⟩
  let q := fun z : ↥halfPlane => C.proj z
  obtain ⟨U,op,mem,inj⟩ := C.covering.isLocalHomeomorph.isLocallyInjective A
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds mem)
  let r := d/2
  have hr : 0 < r := half_pos hd
  have pa : 0 < a.im := ha
  refine ⟨q '' Metric.ball A r,(C.covering.isOpenMap _ Metric.isOpen_ball).mem_nhds
    (mem_image_of_mem q (Metric.mem_ball_self hr)),
    Real.arsinh (r / (2*(a.im+r)+r)),Real.arsinh_pos_iff.mpr (by positivity),?_⟩
  rintro g t ⟨z,hz,e⟩
  have cov : IsCoveringMap (id : X → X) := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    exact (Homeomorph.refl X).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => finite_singleton x) (Homeomorph.refl X).isLocalHomeomorph.isLocalHomeomorphOn
  obtain ⟨k,hk,eq⟩ := LiftLines.identify (C := C) (D := C) cov mdifferentiable_id
    z.property (g.liftLine.upper t) e
  let l := LiftLines.move g.liftLine (g.liftLine.upper t) z.property hk
  have st : l.point t = z.val := by simp [l,LiftLines.move,changeBase,cay,uncay]
  let w : ↥halfPlane := ⟨_,l.upper (t+g.length)⟩
  have same : q w = q z := (eq _ (g.liftLine.upper (t+g.length))).trans
    ((g.periodic t).trans e.symm)
  have sep : r ≤ ‖(z.val - w.val)‖ := by
    by_contra! h
    have hw : dist w z < r := by rw [dist_comm]; change dist z.val w.val < r; rwa [dist_eq_norm]
    have hza := Metric.mem_ball.mp hz
    have zw : z = w := inj (sub (Metric.mem_ball.mpr (hza.trans (half_lt_self hd))))
      (sub (Metric.mem_ball.mpr (by unfold r at *; linarith [dist_triangle w z A]))) same.symm
    exact g.pos.ne' (by linarith [l.injective (st.trans (congrArg Subtype.val zw))])
  have le : z.val.im ≤ a.im+r := by
    have h : ‖z.val - a‖ < r := by rw [← dist_eq_norm]; exact hz
    simpa [Complex.sub_im,sub_le_iff_le_add',add_comm] using
      (Complex.im_le_norm (z.val-a)).trans h.le
  have cross := Complex.im_le_norm (w.val-z.val)
  rw [Complex.sub_im,norm_sub_rev] at cross
  have pz : 0 < z.val.im := z.property
  have pw : 0 < w.val.im := w.property
  have am : 2*Real.sqrt (z.val.im*w.val.im) ≤ z.val.im + w.val.im := by
    nlinarith [Real.sq_sqrt (mul_pos pz pw).le, sq_nonneg (z.val.im - w.val.im),
      Real.sqrt_nonneg (z.val.im*w.val.im)]
  have distL : planeDist z.val w.val = g.length := by
    simpa only [st, sub_add_cancel_left,abs_neg,abs_of_pos g.pos] using l.unitSpeed t (t+g.length)
  rw [← distL,planeDist,Real.arsinh_le_arsinh,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left am hr.le,
    mul_le_mul_of_nonneg_left (show z.val.im + w.val.im ≤ 2*(a.im+r)+‖z.val-w.val‖ by linarith) hr.le,
    mul_le_mul_of_nonneg_left sep (show 0 ≤ 2*(a.im+r) by positivity)]

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
attribute [local instance] Punctured.topology Punctured.hausdorff Punctured.charted Punctured.analytic
  MarkedRiemannSurface.topology MarkedRiemannSurface.hausdorff MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic

theorem _root_.Surface.FiniteType.systole [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Surface.FiniteType.Negative S P)
    (x : TeichmullerSpace S P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C, Surface.FiniteType.Essential P C → ε ≤ geodesicLength x C := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨A,ca⟩ := External.finite_uniformization fin neg M
  let B (V : Set S) := ∃ ε : ℝ, 0 < ε ∧ ∀ g : ClosedGeodesic A.cover, g.Simple →
    ∀ t, A.route g t ∈ V → ε ≤ g.length
  have glue (K : Set S) (c : IsCompact K) (near : ∀ p ∈ K, ∃ V ∈ 𝓝 p, B V) : B K := by
    refine c.induction_on (p := B) ⟨1,one_pos,fun _ _ _ h => h.elim⟩ ?_ ?_ ?_
    · rintro U V sub ⟨e,he,le⟩
      exact ⟨e,he,fun g hg t ht => le g hg t (sub ht)⟩
    · rintro U V ⟨a,ha,la⟩ ⟨b,hb,lb⟩
      exact ⟨min a b,lt_min ha hb,fun g hg t h =>
        h.elim (fun hu => (min_le_left _ _).trans (la g hg t hu))
          (fun hv => (min_le_right _ _).trans (lb g hg t hv))⟩
    · intro p hp
      obtain ⟨V,hv,v⟩ := near p hp
      exact ⟨V,nhdsWithin_le_nhds hv,v⟩
  have regular (p : S) (hp : p ∉ P) : ∃ V ∈ 𝓝 p, B V := by
    obtain ⟨y,hy⟩ := A.mark.surjective ⟨p,hp⟩
    have eq : A.coord y = p := congrArg Subtype.val hy
    obtain ⟨V,hv,e,he,le⟩ := local_period A.cover y
    refine ⟨A.coord '' V,eq ▸ (A.embedding fin).isOpenMap.image_mem_nhds hv,
      e,he,fun g _ t ht => le g (g.length*t) ?_⟩
    exact A.inj.mem_set_image.mp ht
  have all : B univ := by
    apply glue _ isCompact_univ
    intro p _
    obtain ⟨V,hv,small⟩ := HyperbolicSurface.Representatives.local_heights fin M p
    obtain ⟨U,hu,cl,sub⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem hv (fin.sdiff.isClosed.isOpen_compl.mem_nhds
        (show p ∈ (P \ {p})ᶜ by simp)))
    have bd : B (U \ interior U) := by
      apply glue _ (cl.sdiff isOpen_interior).isCompact
      intro z hz
      apply regular z
      intro h
      exact (sub hz.1).2 ⟨h,fun e => hz.2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr hu)⟩
    obtain ⟨e,he,le⟩ := bd
    refine ⟨interior U,interior_mem_nhds.mpr hu,e,he,?_⟩
    intro g hg t ht
    have cg := A.simple g hg
    by_contra! lt
    have whole : range (A.route g) ⊆ interior U ∪ Uᶜ := by
      rintro _ ⟨s,rfl⟩
      by_cases hs : A.route g s ∈ U
      · exact Or.inl (by_contra fun hn => lt.not_ge (le g hg s ⟨hs,hn⟩))
      exact Or.inr hs
    rcases (isPreconnected_range cg.cont).subset_or_subset isOpen_interior cl.isOpen_compl
      (disjoint_left.mpr fun _ hi ho => ho (interior_subset hi)) whole with inside | outside
    · obtain ⟨H,C,_,core⟩ := External.cyclic_strip inferInstance inferInstance g
      have pos := add_pos C.pos zero_lt_one
      obtain ⟨u,hol,av,per,free⟩ := small _ cg.cont cg.period (fun _ => A.avoid _)
        (fun s => (sub (interior_subset (inside (mem_range_self s)))).1) _ pos
      exact (lt_add_one H).not_ge (A.bound fin ca g C core pos u hol av per free)
    · exact outside (mem_range_self t) (interior_subset ht)
  obtain ⟨e,he,le⟩ := all
  refine ⟨e,he,?_⟩
  intro C hc
  obtain ⟨g,hg,_,eq,_⟩ := A.straightening fin ca hc
  exact (le g hg 0 trivial).trans_eq eq.symm

end Surface
end
