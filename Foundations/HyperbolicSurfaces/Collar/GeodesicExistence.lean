/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.LoopLift
public import Foundations.HyperbolicSurfaces.Collar.AffineAxis

@[expose] public section
/-! # The analytic part of geodesic representative existence

Every closed loop on a hyperbolic Riemann surface either has a periodic
geodesic freely homotopic to it (possibly traversed more than once), or
has holomorphic representatives on strips of arbitrarily large height.
The latter alternative corresponds to trivial or parabolic monodromy.
The dichotomy does not use the simple-geodesic existence input.
-/
open Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface.Collar.Cuts
open Curves

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- In affine coordinates, nonunit slope gives a periodic geodesic
in the free homotopy class. No pre-existing closed geodesic is needed. -/
theorem _root_.HyperbolicSurface.geodesic_of_affine_period (D : Cover Y) (f : ℝ → Y)
    {q : ℂ → ℂ} {v : ContinuousMap I ℂ} {a b : ℝ}
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q halfPlane)
    (into : MapsTo q halfPlane halfPlane)
    (dist : ∀ z ∈ halfPlane, ∀ w ∈ halfPlane, planeDist (q z) (q w) = planeDist z w)
    (ha : 0 < a) (ne : a ≠ 1)
    (deck : ∀ z ∈ halfPlane, D.proj (q ((a:ℂ)*z+b)) = D.proj (q z))
    (hv : ∀ s, v s ∈ halfPlane) (first : ∀ s : I, D.proj (q (v s)) = f s)
    (ev : v 1 = (a:ℂ)*v 0+b) :
    ∃ (g : ClosedGeodesic D) (L : ℝ), 0 < L ∧ Periodic g.path L ∧
      Move ∅ f (fun t => g.path (L*t)) := by
  have hp := D.holomorphic.comp hol into
  obtain ⟨r,L,pos,cr,hr,dr,step⟩ := vertical_period ha ne b
  let l : GeodesicLine := ⟨q ∘ r,hol.continuousOn.comp_continuous cr hr,
    fun t => into (hr t),fun s t => (dist _ (hr s) _ (hr t)).trans (dr s t)⟩
  have per : Periodic (D.proj ∘ l.point) L := by
    intro t
    change D.proj (q (r (t+L))) = D.proj (q (r t))
    rw [step,deck _ (hr t)]
  have move : Move ∅ f (fun t => D.proj (l.point (L*t))) := by
    exact interpolate hp.continuousOn deck v.continuous
      (w := fun s => r (L*(s:ℝ))) (by fun_prop) hv (fun _ => hr _) ev
      (by simpa using step 0) first (fun _ => rfl)
  obtain ⟨g,hg⟩ := LiftLines.close D l pos per
  exact ⟨g,L,pos,hg ▸ per,by simpa only [hg, comp_apply] using move⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
/-- Unit affine slope produces strip representatives of arbitrary height,
including the case of trivial monodromy. -/
theorem _root_.HyperbolicSurface.strips_of_translation (D : Cover Y) (f : ℝ → Y)
    {q : ℂ → ℂ} {v : ContinuousMap I ℂ} {b : ℝ}
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q halfPlane)
    (into : MapsTo q halfPlane halfPlane)
    (deck : ∀ z ∈ halfPlane, D.proj (q (z+b)) = D.proj (q z))
    (hv : ∀ s, v s ∈ halfPlane) (first : ∀ s : I, D.proj (q (v s)) = f s)
    (ev : v 1 = v 0+b) (m : ℝ) (pos : 0 < m) :
    ∃ u : ℂ → Y, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) ∧
      (∀ z ∈ Strip m, u (z+1) = u z) ∧ Move ∅ f (fun t : ℝ => u t) := by
  let p := D.proj ∘ q
  have hp := D.holomorphic.comp hol into
  let w (z : ℂ) := b * z + Complex.I * ((|b| * (m/2) + 1 : ℝ) : ℂ)
  have step (z : ℂ) : w (z+1) = w z + b := by unfold w; ring
  have iw : MapsTo w (Strip m) halfPlane := by
    intro z hz
    change |z.im| < m/2 at hz
    have le := mul_le_mul_of_nonneg_left hz.le (abs_nonneg b)
    rw [← abs_mul] at le
    simp [halfPlane,w]
    linarith [neg_le_abs (b*z.im)]
  have holw : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) w :=
    (show Differentiable ℂ w by unfold w; fun_prop).mdifferentiable
  have move : Move ∅ f (fun t : ℝ => p (w t)) := by
    refine interpolate (a := 1) (b := b) hp.continuousOn (by simpa [p] using deck)
      v.continuous (w := fun s => w (s:ℝ)) (by unfold w; fun_prop) hv
      (fun s => iw (Strip.real pos _)) (by simpa using ev) ?_ first (fun _ => rfl)
    simpa using step 0
  refine ⟨p ∘ w,hp.comp holw.mdifferentiableOn iw,?_,move⟩
  intro z hz
  exact (congrArg p (step z)).trans (deck _ (iw hz))

/-- A dichotomy for an arbitrary loop, before proving that essential
simple curves have hyperbolic monodromy and straighten by isotopy. -/
theorem _root_.HyperbolicSurface.geodesic_or_arbitrary_strips (D : Cover Y) (f : ℝ → Y)
    (cf : Continuous f) (per : Periodic f 1) :
    (∃ (g : ClosedGeodesic D) (L : ℝ), 0 < L ∧ Periodic g.path L ∧
      Move ∅ f (fun t => g.path (L*t))) ∨
    (∀ m : ℝ, 0 < m → ∃ u : ℂ → Y, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) ∧
      (∀ z ∈ Strip m, u (z+1) = u z) ∧ Move ∅ f (fun t : ℝ => u t)) := by
  let r : ContinuousMap I Y := ⟨fun t => f t,cf.comp continuous_subtypeVal⟩
  have ends : r 0 = r 1 := per.eq.symm
  obtain ⟨q,v,a,b,hol,into,dist,ha,deck,hv,first,ev⟩ := normalize_loop D r ends
  by_cases eq : a = 1
  · subst a
    right
    exact fun m hm => HyperbolicSurface.strips_of_translation D f hol into (by simpa using deck)
      hv first (by simpa using ev) m hm
  · exact Or.inl (HyperbolicSurface.geodesic_of_affine_period D f hol into dist ha eq deck hv first ev)

/-- A finite upper bound on the heights of all holomorphic strip
representatives is sufficient for existence of a closed geodesic in
the class, up to a possibly nonprimitive traversal. -/
theorem _root_.HyperbolicSurface.geodesic_of_bounded_strips (D : Cover Y) (f : ℝ → Y)
    (cf : Continuous f) (per : Periodic f 1) (H : ℝ)
    (bound : ∀ m : ℝ, 0 < m → ∀ u : ℂ → Y,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) →
      (∀ z ∈ Strip m, u (z+1) = u z) → Move ∅ f (fun t : ℝ => u t) → m ≤ H) :
    ∃ (g : ClosedGeodesic D) (L : ℝ), 0 < L ∧ Periodic g.path L ∧
      Move ∅ f (fun t => g.path (L*t)) := by
  rcases HyperbolicSurface.geodesic_or_arbitrary_strips D f cf per with yes | no
  · exact yes
  · have pos : 0 < max H 0 + 1 := by linarith [le_max_right H 0]
    obtain ⟨u,hu,hp,hm⟩ := no _ pos
    have le := bound _ pos u hu hp hm
    linarith [le_max_left H 0]

end Surface.Collar.Cuts
