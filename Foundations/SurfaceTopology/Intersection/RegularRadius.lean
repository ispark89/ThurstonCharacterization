/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticBase

@[expose] public section
/-! # Regular radii for holomorphic cylinder cores

The image of the differentiable critical set in one real dimension has
measure zero. Applying this to the squared radius allows one to move a
round circle to a nearby regular level for a cylinder core.
-/
open Set Function Surface Thurston Thurston.Sphere Topology Filter MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Intersection

/-- Every interval of positive radii contains a value which is regular
at all differentiability points in its fiber. -/
theorem regular_radius (f : ℝ → ℝ) {a b : ℝ} (_ha : 0 < a) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, ∀ x, f x = r → DifferentiableAt ℝ f x → deriv f x ≠ 0 := by
  let K := {x : ℝ | DifferentiableAt ℝ f x ∧ deriv f x = 0}
  have critical (x : ℝ) (hx : x ∈ K) : HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) K x := by
    have h := hx.1.hasDerivAt.hasFDerivAt
    rw [hx.2,ContinuousLinearMap.toSpanSingleton_zero] at h
    exact h.hasFDerivWithinAt
  have det : (0 : ℝ →L[ℝ] ℝ).det = 0 := by
    simp [ContinuousLinearMap.det]
  have null : volume (f '' K) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fun _ => 0)
      volume critical (fun _ _ => det)
  have pos : 0 < volume (Ioo a b) := isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)
  have miss : ¬ Ioo a b ⊆ f '' K := fun inc => pos.ne' (measure_mono_null inc null)
  obtain ⟨r,hr,out⟩ := not_subset.mp miss
  exact ⟨r,hr,fun x eq diff hz => out ⟨x,⟨diff,hz⟩,eq⟩⟩

variable {P : Set Y}

/-- The squared radius of the central line of a cylinder is
differentiable in real time at each point in the finite chart. -/
theorem cylinder_radius_differentiable (A : SphereQuadratic.Cylinder P)
    {x : ℝ} (finite : A.g x ≠ ∞) :
    DifferentiableAt ℝ (fun t : ℝ => ‖south (A.g t)‖ ^ 2) x := by
  have op : IsOpen (strip A.h) := isOpen_lt Complex.continuous_im.abs continuous_const
  have mem : (x : ℂ) ∈ strip A.h := by simpa [strip] using half_pos A.hpos
  have hf := A.hol.mdifferentiableAt (op.mem_nhds mem)
  have d := mdifferentiable_chart (I := 𝓘(ℂ)) ((0:ℂ):Y)
  rw [chart_coe] at d
  have dc : DifferentiableAt ℂ (fun t => south (A.g t)) (x : ℂ) :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((d.mdifferentiableAt (show A.g x ∈ south.source by rwa [south_source])).comp _ hf)
  exact ((dc.restrictScalars ℝ).comp x (Complex.differentiable_ofReal x)).norm_sq ℝ

/-- A round circle of a nearby radius is a regular squared-radius
level on the part of the cylinder core inside the finite chart. -/
theorem cylinder_regular_radius (A : SphereQuadratic.Cylinder P)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, ∀ x : ℝ, A.g x ≠ ∞ → ‖south (A.g x)‖ = r →
      deriv (fun t : ℝ => ‖south (A.g t)‖ ^ 2) x ≠ 0 := by
  have hb := ha.trans hab
  obtain ⟨s,hs,reg⟩ := regular_radius (fun t : ℝ => ‖south (A.g t)‖ ^ 2)
    (sq_pos_of_pos ha) ((sq_lt_sq₀ ha.le hb.le).mpr hab)
  have pos := (sq_pos_of_pos ha).trans hs.1
  refine ⟨Real.sqrt s,⟨(Real.lt_sqrt ha.le).mpr hs.1,
    (Real.sqrt_lt pos.le hb.le).mpr hs.2⟩,?_⟩
  intro x hx eq
  exact reg x (by rw [eq, Real.sq_sqrt pos.le]) (cylinder_radius_differentiable A hx)

end Surface.Intersection
end
