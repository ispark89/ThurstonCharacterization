/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.GeodesicExistence

@[expose] public section
/-! Compact-set exclusion of parabolic monodromy, without assuming a geodesic
representative exists. -/
open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface.Collar.Cuts
open Curves Polar

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

/-- On a neighborhood of each basepoint, distinct lifts of the same point
are uniformly separated in the hyperbolic metric. -/
theorem local_deck_displacement (C : Cover Y) (p : Y) :
    ∃ V ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℂ,
      a ∈ halfPlane → b ∈ halfPlane → C.proj a ∈ V →
      C.proj a = C.proj b → a ≠ b → ε ≤ planeDist a b := by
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
  rintro x y hx hy ⟨z,hz,e⟩ same ne
  have cov : IsCoveringMap (id : Y → Y) := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    exact (Homeomorph.refl Y).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => finite_singleton x) (Homeomorph.refl Y).isLocalHomeomorph.isLocalHomeomorphOn
  obtain ⟨k,hk,eq⟩ := LiftLines.identify (C := C) (D := C) cov mdifferentiable_id z.property hx e
  let F := changeBase x z.val k
  have st : F x = z.val := by simp [F,changeBase,cay,uncay]
  let w : ↥halfPlane := ⟨F y,changeBase_on hx z.property hk hy⟩
  have same' : q w = q z := (eq y hy).trans (same.symm.trans e.symm)
  have de := changeBase_dist hx z.property hk hx hy
  change planeDist (F x) (F y) = _ at de
  -- Keep the isometry equation in its original form.
  have sep : r ≤ ‖(z.val - w.val)‖ := by
    by_contra! h
    have hw : dist w z < r := by rw [dist_comm]; change dist z.val w.val < r; rwa [dist_eq_norm]
    have hza := Metric.mem_ball.mp hz
    have zw : z = w := inj (sub (Metric.mem_ball.mpr (hza.trans (half_lt_self hd))))
      (sub (Metric.mem_ball.mpr (by unfold r at *; linarith [dist_triangle w z A]))) same'.symm
    have ze : z.val = F y := congrArg Subtype.val zw
    rw [st,ze] at de
    simp [planeDist] at de
    have pos : 0 < planeDist x y := by
      unfold planeDist
      apply Real.arsinh_pos_iff.mpr
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) (by
        have : 0 < x.im := hx
        have : 0 < y.im := hy
        positivity)
    change 0 = planeDist x y at de
    linarith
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
  rw [← de,st,planeDist,Real.arsinh_le_arsinh,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left am hr.le,
    mul_le_mul_of_nonneg_left (show z.val.im + w.val.im ≤ 2*(a.im+r)+‖z.val-w.val‖ by linarith) hr.le,
    mul_le_mul_of_nonneg_left sep (show 0 ≤ 2*(a.im+r) by positivity)]

/-- A compact core has a uniform positive lower bound on all nontrivial deck
displacements. This applies to parabolic as well as hyperbolic elements. -/
theorem compact_deck_displacement (C : Cover Y) (K : Set Y) (hk : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℂ,
      a ∈ halfPlane → b ∈ halfPlane → C.proj a ∈ K →
      C.proj a = C.proj b → a ≠ b → ε ≤ planeDist a b := by
  let B (V : Set Y) := ∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℂ,
    a ∈ halfPlane → b ∈ halfPlane → C.proj a ∈ V →
    C.proj a = C.proj b → a ≠ b → ε ≤ planeDist a b
  change B K
  refine hk.induction_on (p := B) ⟨1,one_pos,fun _ _ _ _ h => h.elim⟩ ?_ ?_ ?_
  · rintro U V sub ⟨e,he,bd⟩
    exact ⟨e,he,fun a b ha hb h => bd a b ha hb (sub h)⟩
  · rintro U V ⟨a,ha,la⟩ ⟨b,hb,lb⟩
    exact ⟨min a b,lt_min ha hb,fun x y hx hy h he hn =>
      h.elim (fun hu => (min_le_left _ _).trans (la x y hx hy hu he hn))
        (fun hv => (min_le_right _ _).trans (lb x y hx hy hv he hn))⟩
  · intro p hp
    obtain ⟨V,hV,e,he,bd⟩ := local_deck_displacement C p
    exact ⟨V,nhdsWithin_le_nhds hV,e,he,bd⟩

/-- Existence of a periodic geodesic for a noncontractible free homotopy
class whose representatives must meet some compact set. The primitive
period and isotopy of simple representatives are separate issues. -/
theorem geodesic_of_compact_core (D : Cover Y) (f : ℝ → Y)
    (cf : Continuous f) (per : Periodic f 1)
    (K : Set Y) (hk : IsCompact K)
    (nontrivial : ∀ y : Y, ¬ Move ∅ f (fun _ => y))
    (hits : ∀ g : ℝ → Y, Continuous g → Periodic g 1 →
      Move ∅ f g → ∃ t, g t ∈ K) :
    ∃ (g : ClosedGeodesic D) (L : ℝ), 0 < L ∧ Periodic g.path L ∧
      Move ∅ f (fun t => g.path (L*t)) := by
  let r : ContinuousMap I Y := ⟨fun t => f t,cf.comp continuous_subtypeVal⟩
  have ends : r 0 = r 1 := per.eq.symm
  obtain ⟨q,v,a,b,hol,into,dist,ha,deck,hv,first,ev⟩ := normalize_loop D r ends
  by_cases ne : a ≠ 1
  · exact HyperbolicSurface.geodesic_of_affine_period D f hol into dist ha ne deck hv first ev
  have ne' : a = 1 := not_not.mp ne
  subst a
  have dt : ∀ z ∈ halfPlane, D.proj (q (z+b)) = D.proj (q z) := by simpa using deck
  have ev' : v 1 = v 0+b := by simpa using ev
  by_cases bn : b = 0
  · subst b
    apply (nontrivial (D.proj (q (v 0))) _).elim
    refine interpolate (a := 1) (b := 0) (D.holomorphic.comp hol into).continuousOn
      deck v.continuous continuous_const hv (fun _ => hv 0) ev ?_ first (fun _ => rfl)
    simp
  obtain ⟨ε,hε,bound⟩ := compact_deck_displacement D K hk
  let R : ℝ := |b| / (2 * Real.sinh ε) + 1
  have sp : 0 < Real.sinh ε := Real.sinh_pos_iff.mpr hε
  have rp : 0 < R := by positivity
  let w (t : ℝ) : ℂ := (b*t : ℝ) + (R:ℂ)*Complex.I
  have wi (t : ℝ) : (w t).im = R := by simp [w]
  have wu (t : ℝ) : w t ∈ halfPlane := by change 0 < (w t).im; rwa [wi]
  have step (t : ℝ) : w (t+1) = w t + b := by unfold w; push_cast; ring
  let g : ℝ → Y := D.proj ∘ q ∘ w
  have cg : Continuous g := (D.holomorphic.comp hol into).continuousOn.comp_continuous
    (by unfold w; fun_prop) wu
  have pg : Periodic g 1 := fun t => by change D.proj (q (w (t+1))) = _; rw [step,dt _ (wu t)]; rfl
  have mv : Move ∅ f g := by
    refine interpolate (a := 1) (b := b) (D.holomorphic.comp hol into).continuousOn deck
      v.continuous (show Continuous (fun s : I => w s) by unfold w; fun_prop) hv (fun s => wu s) ev ?_ first (fun _ => rfl)
    simpa using step 0
  obtain ⟨t,ht⟩ := hits g cg pg mv
  have small : planeDist (w t) (w (t+1)) < ε := by
    unfold planeDist
    rw [step,show w t - (w t + (b:ℂ)) = -(b:ℂ) by ring,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,wi,show (w t + (b:ℂ)).im = R by simp [wi],
      Real.sqrt_mul_self rp.le,← Real.arsinh_sinh ε,Real.arsinh_lt_arsinh,
      div_lt_iff₀ (by positivity)]
    dsimp [R]
    have h : 2 * Real.sinh ε ≠ 0 := by positivity
    field_simp
    nlinarith
  have neq : q (w t) ≠ q (w (t+1)) := by
    intro eq
    have d := dist _ (wu t) _ (wu (t+1))
    rw [eq,planeDist] at d
    simp at d
    have pos : 0 < planeDist (w t) (w (t+1)) := by
      unfold planeDist
      rw [step,show w t - (w t + (b:ℂ)) = -(b:ℂ) by ring,norm_neg,Complex.norm_real,
        Real.norm_eq_abs,wi,show (w t + (b:ℂ)).im = R by simp [wi]]
      exact Real.arsinh_pos_iff.mpr (div_pos (abs_pos.mpr bn) (by positivity))
    linarith
  have bd := bound _ _ (into (wu t)) (into (wu (t+1))) ht (pg t).symm neq
  rw [dist _ (wu t) _ (wu (t+1))] at bd
  linarith

end Surface.Collar.Cuts
end
