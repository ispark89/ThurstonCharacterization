/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation

@[expose] public section
open Surface Surface.FiniteType
/-! # Gluing straight coordinate changes between cylinders

Two affine lifts agreeing after projection on an open set have the same
real slope, and their translations differ by an integral period. Hence every
choice of lift near one point works throughout the connected source strip. -/
open Set Filter Topology
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

def _root_.Surface.FiniteType.Cylinder.LocalStraight (B A : Cylinder P) (z : ℂ) : Prop :=
  ∃ (s : ℝ) (t : ℂ), 0 < |s| ∧ |s| * B.c = A.c ∧
    ∀ᶠ w in 𝓝 z, (s : ℂ) * w + t ∈ strip A.h ∧ B.g w = A.g ((s : ℂ) * w + t)

private def matchesNear (B A : Cylinder P) (z : ℂ) (s : ℝ) (t : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, (s : ℂ) * w + t ∈ strip A.h ∧ B.g w = A.g ((s : ℂ) * w + t)

private theorem period {B A : Cylinder P} {x : ℂ} {s r : ℝ} {t u : ℂ}
    (e : matchesNear B A x s t) (f : matchesNear B A x r u) :
    s = r ∧ ∃ k : ℤ, t = u + (k : ℂ) * (A.c : ℂ) := by
  have overlap : ∀ᶠ z in 𝓝 x, ∃ k : ℤ,
      (s : ℂ) * z + t = (r : ℂ) * z + u + (k : ℂ) * (A.c : ℂ) := by
    filter_upwards [e,f] with z ez fz
    exact (A.embedded _ ez.1 _ fz.1).mp (ez.2.symm.trans fz.2)
  have im : ∀ᶠ z in 𝓝 x, s * z.im + t.im = r * z.im + u.im := by
    filter_upwards [overlap] with z hz
    obtain ⟨k,hk⟩ := hz
    simpa using congrArg Complex.im hk
  have eq : s = r := by
    obtain ⟨δ,hδ,bd⟩ := Metric.eventually_nhds_iff.mp im
    have hz : dist (x + ((δ/2 : ℝ) : ℂ) * Complex.I) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have h := bd hz
    simp at h
    exact (mul_right_cancel₀ hδ.ne' (show s * δ = r * δ by linarith [im.self_of_nhds]))
  subst r
  obtain ⟨k,hk⟩ := overlap.self_of_nhds
  exact ⟨rfl,k,add_left_cancel (hk.trans (add_assoc _ _ _))⟩

private theorem transport {B A : Cylinder P} {x y : ℂ} {s r : ℝ} {t u : ℂ}
    (e : matchesNear B A x s t) (f : matchesNear B A x r u) (g : matchesNear B A y r u) :
    matchesNear B A y s t := by
  obtain ⟨rfl,k,rfl⟩ := period e f
  unfold matchesNear
  filter_upwards [g] with z hz
  rw [← add_assoc]
  have inStrip : (s : ℂ) * z + u + (k : ℂ) * (A.c : ℂ) ∈ strip A.h := by
    simpa [strip] using hz.1
  exact ⟨inStrip,hz.2.trans ((A.embedded _ inStrip _ hz.1).mpr ⟨k,rfl⟩).symm⟩

theorem _root_.Surface.FiniteType.Cylinder.straight_of_local (B A : Cylinder P)
    (h : ∀ z ∈ strip B.h, B.LocalStraight A z) : B.StraightIn A := by
  have cn : IsPreconnected (strip B.h) := by
    have e : strip B.h = Complex.imLm ⁻¹' Ioo (-(B.h / 2)) (B.h / 2) := by
      ext z
      change |z.im| < B.h / 2 ↔ -(B.h / 2) < z.im ∧ z.im < B.h / 2
      exact abs_lt
    rw [e]
    exact ((convex_Ioo _ _).linear_preimage Complex.imLm).isPreconnected
  let R (x y : ℂ) := ∀ s t, matchesNear B A x s t ↔ matchesNear B A y s t
  have step : ∀ x ∈ strip B.h, ∀ᶠ y in 𝓝[strip B.h] x, R x y := by
    intro x hx
    obtain ⟨r,u,_,_,f⟩ := h x hx
    filter_upwards [f.eventually_nhds.filter_mono nhdsWithin_le_nhds] with y g
    exact fun _ _ => ⟨fun e => transport e f g,fun e => transport e g f⟩
  have zero : 0 ∈ strip B.h := by
    simpa [strip] using half_pos B.hpos
  obtain ⟨s,t,hs,cs,st⟩ := h 0 zero
  refine ⟨s,t,hs,cs,?_⟩
  intro y hy
  have eq : R 0 y := cn.induction₂ R step
    (fun _ _ _ _ _ _ e f a b => (e a b).trans (f a b))
    (fun _ _ _ _ e a b => (e a b).symm) zero hy
  have ev := (eq s t).mp st
  exact ev.self_of_nhds

end RiemannSurface.Flat
end
