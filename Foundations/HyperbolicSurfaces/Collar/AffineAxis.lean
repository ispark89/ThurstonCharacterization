/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.CollarCuts
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves

@[expose] public section
/-! # Straightening an affine period in the half-plane

A nontrivial parabolic period would give arbitrarily high holomorphic
cylinders after filling. The cyclic strip of a closed geodesic rules
this out. For a hyperbolic period the vertical line through its finite
fixed point gives the axis, with the sign fixed by the period.
-/
open Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface.Collar.Cuts
open Polar Curves

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] {P : Finset X} {C : Cover X} {D : Cover Y}

omit [ChartedSpace ℂ Y] in
/-- Interpolation respects the same real affine endpoint identification. -/
theorem interpolate {p : ℂ → Y} (cp : ContinuousOn p halfPlane) {a b : ℝ}
    (deck : ∀ z ∈ halfPlane, p ((a:ℂ)*z+b) = p z)
    {v w : I → ℂ} (cv : Continuous v) (cw : Continuous w)
    (hv : ∀ s, v s ∈ halfPlane) (hw : ∀ s, w s ∈ halfPlane)
    (ev : v 1 = (a:ℂ)*v 0+b) (ew : w 1 = (a:ℂ)*w 0+b)
    {f h : ℝ → Y} (first : ∀ s : I, p (v s) = f s) (last : ∀ s : I, p (w s) = h s) :
    Move ∅ f h := by
  let V (z : I × I) := (1 - (z.1:ℝ)) • v z.2 + (z.1:ℝ) • w z.2
  have into (z) : V z ∈ halfPlane := by
    have convex : Convex ℝ halfPlane := convex_halfSpace_gt Complex.imLm.isLinear _
    exact convex (hv z.2) (hw z.2) (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)
  have cont : Continuous (p ∘ V) := cp.comp_continuous (by unfold V; fun_prop) into
  refine ⟨⟨_,cont⟩, fun _ e => e, ?_, ?_, ?_⟩
  · intro t
    change p (V (t,0)) = p (V (t,1))
    rw [show V (t,1) = (a:ℂ) * V (t,0) + b by
      simp only [V,ev,ew,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
      ring,deck _ (into _)]
  · intro s
    change p (V (0,s)) = _
    simpa [V] using first s
  · intro s
    change p (V (1,s)) = _
    simpa [V] using last s

theorem vertical_dist (s t c : ℝ) :
    planeDist (axis s + c) (axis t + c) = |s - t| := by
  have e : planeDist (axis s + c) (axis t + c) = planeDist (axis s) (axis t) := by
    simp [planeDist]
  rw [e]
  have h := axis_quad s t
  rw [quad_dist (axis_upper _) (axis_upper _)] at h
  apply Real.sinh_strictMono.injective
  apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr <| Semicircle.dist_nonneg _ _)
    (Real.sinh_nonneg_iff.mpr <| abs_nonneg _)).mp
  cases le_total 0 (s-t) with
  | inl p => rwa [abs_of_nonneg p]
  | inr p => rwa [abs_of_nonpos p,Real.sinh_neg,neg_sq]

theorem vertical_period {a : ℝ} (ha : 0 < a) (ne : a ≠ 1) (b : ℝ) :
    ∃ (r : ℝ → ℂ) (L : ℝ), 0 < L ∧ Continuous r ∧ (∀ t, r t ∈ halfPlane) ∧
      (∀ s t, planeDist (r s) (r t) = |s - t|) ∧ ∀ t, r (t+L) = (a:ℂ)*r t+b := by
  let c := b / (1-a)
  have fixed : (a:ℂ) * c + b = (c:ℂ) := by
    have eq : a*c + b = c := by
      have := div_mul_cancel₀ b (sub_ne_zero.mpr ne.symm)
      dsimp [c]
      linarith
    exact_mod_cast eq
  have log : Real.log a ≠ 0 := fun h => ne (by rw [← Real.exp_log ha,h,Real.exp_zero])
  obtain ⟨ε,L,pos,sgn,eq⟩ : ∃ ε L : ℝ, 0 < L ∧ (ε = 1 ∨ ε = -1) ∧ 2*ε*L = Real.log a := by
    rcases lt_or_gt_of_ne log with neg | pos
    · exact ⟨-1,-Real.log a/2,by linarith,Or.inr rfl,by ring⟩
    · exact ⟨1,Real.log a/2,by positivity,Or.inl rfl,by ring⟩
  refine ⟨fun t => axis (ε*t) + c,L,pos,by unfold axis; fun_prop,?_,?_,?_⟩
  · intro t
    simpa [halfPlane] using axis_upper (ε*t)
  · intro s t
    rw [vertical_dist]
    rcases sgn with rfl|rfl
    · simp
    rw [show -1*s - -1*t = -(s-t) by ring,abs_neg]
  · intro t
    simp only [axis,show 2*(ε*(t+L)) = 2*(ε*t) + Real.log a by rw [← eq];ring,
      Real.exp_add,Real.exp_log ha,Complex.ofReal_mul]
    linear_combination -fixed

variable [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem joined (j : Filling Y P) {u : ℝ → X} {f h : ℝ → Y}
    (left : Move ∅ u (j.incl ∘ f)) (right : Move ∅ f h) :
    Move ∅ u (j.incl ∘ h) := by
  obtain ⟨H,_,cl,s,e⟩ := right
  exact left.trans ⟨⟨_,j.embedding.continuous.comp H.continuous⟩, fun _ bad => bad,
    fun t => congrArg j.incl (cl t), fun t => congrArg j.incl (s t),
    fun t => congrArg j.incl (e t)⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
/-- Large strips rule out a parabolic (or trivial) period. The vertical
translation of the strip depends on its height, not its horizontal period. -/
theorem not_parabolic (j : Filling Y P) (g : ClosedGeodesic C) {f : ℝ → Y}
    (hom : Move ∅ (fun t => g.path (g.length*t)) (j.incl ∘ f))
    {p : ℂ → Y} (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p halfPlane)
    {v : ContinuousMap I ℂ} (hv : ∀ s, v s ∈ halfPlane)
    (first : ∀ s : I, p (v s) = f s)
    {b : ℝ} (deck : ∀ z ∈ halfPlane, p (z+b) = p z) (ev : v 1 = v 0+b) :
    False := by
  obtain ⟨H,B,_,core⟩ := External.cyclic_strip inferInstance inferInstance g
  let m := H + 1
  have pos : 0 < m := add_pos B.pos zero_lt_one
  let w (z : ℂ) := b * z + Complex.I * ((|b| * (m/2) + 1 : ℝ) : ℂ)
  have step (z : ℂ) : w (z+1) = w z + b := by unfold w; ring
  have into : MapsTo w (Strip m) halfPlane := by
    intro z hz
    change |z.im| < m/2 at hz
    have le := mul_le_mul_of_nonneg_left hz.le (abs_nonneg b)
    rw [← abs_mul] at le
    simp [halfPlane,w]
    linarith [neg_le_abs (b*z.im)]
  have holw : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) w :=
    (show Differentiable ℂ w by unfold w; fun_prop).mdifferentiable
  have move : Move ∅ f (fun t : ℝ => p (w t)) := by
    refine interpolate (a := 1) (b := b) hol.continuousOn (by simpa using deck)
      (v.continuous) (w := fun s => w (s:ℝ)) (by unfold w; fun_prop) hv
      (fun s => into (Strip.real pos _)) (by simpa using ev) ?_ first (fun _ => rfl)
    simpa using step 0
  obtain ⟨K,_,closed,start,finish⟩ := joined j hom move
  let u := j.incl ∘ p ∘ w
  have hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) :=
    j.holomorphic.comp_mdifferentiableOn (hol.comp holw.mdifferentiableOn into)
  have per (z) (hz : z ∈ Strip m) : u (z+1) = u z := by
    simp only [u,comp_apply,step,deck _ (into hz)]
  let α : ContinuousMap I (Strip H) :=
    ⟨fun s => ⟨((s : ℝ) : ℂ), Strip.real B.pos _⟩, by fun_prop⟩
  have base (s : I) : K (0,s) = B.p (α s) := (start s).trans (core s).symm
  have wind : α 1 = StripCover.shift 1 (α 0) := by
    apply Subtype.ext
    simp [α, StripCover.shift]
  obtain ⟨β, lift, dw⟩ := B.move_loop K closed α base wind
  obtain ⟨r,hr,_,pr,dr⟩ := B.lift_strip pos u hu per β (fun s => (lift s).trans (finish s)) dw
  exact (lt_add_one H).not_ge (StripEstimate.compare pos B.pos r hr dr 1 (.inl rfl) pr).1

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem affine_line (j : Filling Y P) (g : ClosedGeodesic C) {f : ℝ → Y}
    (hom : Move ∅ (fun t => g.path (g.length*t)) (j.incl ∘ f))
    (D : Cover Y) {q : ℂ → ℂ} {v : ContinuousMap I ℂ} {a b : ℝ}
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q halfPlane)
    (into : MapsTo q halfPlane halfPlane)
    (dist : ∀ z ∈ halfPlane, ∀ w ∈ halfPlane, planeDist (q z) (q w) = planeDist z w)
    (ha : 0 < a) (deck : ∀ z ∈ halfPlane, D.proj (q ((a:ℂ)*z+b)) = D.proj (q z))
    (hv : ∀ s, v s ∈ halfPlane) (first : ∀ s : I, D.proj (q (v s)) = f s)
    (ev : v 1 = (a:ℂ)*v 0+b) :
    ∃ (l : GeodesicLine) (L : ℝ), 0 < L ∧ Periodic (D.proj ∘ l.point) L ∧
      Move ∅ f (fun t => D.proj (l.point (L*t))) := by
  have hp := D.holomorphic.comp hol into
  have ne : a ≠ 1 := by
    rintro rfl
    exact not_parabolic j g hom hp hv first (b := b) (by simpa using deck) (by simpa using ev)
  obtain ⟨r,L,pos,cr,hr,dr,step⟩ := vertical_period ha ne b
  let l : GeodesicLine := ⟨q ∘ r,hol.continuousOn.comp_continuous cr hr,
    fun t => into (hr t),fun s t => (dist _ (hr s) _ (hr t)).trans (dr s t)⟩
  refine ⟨l,L,pos,?_,?_⟩
  · intro t
    change D.proj (q (r (t+L))) = D.proj (q (r t))
    rw [step,deck _ (hr t)]
  · exact interpolate hp.continuousOn deck v.continuous
      (w := fun s => r (L*(s:ℝ))) (by fun_prop) hv (fun _ => hr _) ev
      (by simpa using step 0) first (fun _ => rfl)

end Surface.Collar.Cuts
end
