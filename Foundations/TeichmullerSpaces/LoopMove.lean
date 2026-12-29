/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.CylinderUniformization
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves

@[expose] public section
/-! # Moving the core loop under a change of parametrization

Straight segments in the strip give a free homotopy from the original
core to that of a new parametrization. In the target the isotopy of
markings must be applied to the whole homotopy, including the moving
basepoint of the loop. No simplicity assumption is needed.
-/
open Surface Thurston Set Function
open scoped Manifold unitInterval
noncomputable section
namespace Surface
open Collar

variable {S : Type} [TopologicalSpace S] {P : Set S}

/-- A change of parameter commuting with the unit translation does not
change the oriented free homotopy class of the core. -/
theorem _root_.Surface.Curves.strip_move {h k : ℝ} (ph : 0 < h) (pk : 0 < k)
    {w : ℂ → S} (cw : ContinuousOn w (strip h))
    (aw : ∀ z ∈ strip h, w z ∉ P) (pw : ∀ z ∈ strip h, w (z + 1) = w z)
    {φ : ℂ → ℂ} (cφ : ContinuousOn φ (strip k)) (mφ : MapsTo φ (strip k) (strip h))
    (pφ : ∀ z ∈ strip k, φ (z + 1) = φ z + 1) :
    Surface.Curves.Move P (fun s => w s) (fun s => w (φ s)) := by
  let L (z : I × I) := (1 - (z.1:ℝ)) • ((z.2:ℝ) : ℂ) + (z.1:ℝ) • φ (z.2:ℝ)
  have inside (z : I × I) : L z ∈ strip h :=
    Strip.convex h (Strip.real ph z.2) (mφ (Strip.real pk z.2))
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)
  have cu : Continuous (fun z : I × I => φ (z.2:ℝ)) :=
    cφ.comp_continuous (by fun_prop) (fun z => Strip.real pk z.2)
  have cl : Continuous L := by
    unfold L
    exact Continuous.add (by fun_prop) ((continuous_subtypeVal.comp continuous_fst).smul cu)
  refine ⟨⟨w ∘ L,cw.comp_continuous cl inside⟩,fun z => aw _ (inside z),?_,?_,?_⟩
  · intro t
    have period : φ 1 = φ 0 + 1 := by
      simpa using pφ _ (Strip.real pk 0)
    change w (L (t,0)) = w (L (t,1))
    rw [show L (t,1) = L (t,0) + 1 from by
      simp [L,period,Complex.real_smul]
      ring, pw _ (inside (t,0))]
  · intro s
    change w (L (0,s)) = _
    simp [L]
  · intro s
    change w (L (1,s)) = _
    simp [L]

/-- Move the terminal loop by a marking isotopic to the identity, keeping
the starting loop fixed. -/
theorem _root_.Surface.Curves.move_end {b : S ≃ₜ S}
    (rel : SurfaceIsotopicRel b.toContinuousMap (Homeomorph.refl S).toContinuousMap P)
    {f g : ℝ → S} (m : Surface.Curves.Move P f g) : Surface.Curves.Move P f (b ∘ g) := by
  obtain ⟨H,hH⟩ := rel
  obtain ⟨A,av,per,left,right⟩ := m
  let B : ContinuousMap (I × I) S := ⟨fun z => H.symm (z.1,A z),
    H.symm.continuous.comp (continuous_fst.prodMk A.continuous)⟩
  refine ⟨B,?_,?_,?_,?_⟩
  · intro z hit
    have e : H.symm (z.1,B z) = H.symm (z.1,A z) := H.symm.eq_fst z.1 hit
    have eq : B z = A z := (hH (σ z.1)).injective e
    exact av z (eq ▸ hit)
  · intro t
    exact congrArg (fun x => H.symm (t,x)) (per t)
  · intro s
    exact (H.symm.apply_zero _).trans (left s)
  · intro s
    exact (H.symm.apply_one _).trans (congrArg b (right s))

end Surface
end
