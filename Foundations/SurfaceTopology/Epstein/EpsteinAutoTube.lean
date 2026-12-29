/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinWall
public import Foundations.SurfaceTopology.Annulus.AnnulusCollars

/-! # Assembling a collar from local inward pushes

A push on one patch creates a strip of variable width, possibly zero.
Place this strip before the image of the old strip. Widths add.
Compactness gives finitely many pushes with strictly positive total
width at every point of the curve.
-/
@[expose] public section
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {C A B : Set S}

structure Strip (C A : Set S) where
  w : C → ℝ
  cw : Continuous w
  nn : ∀ x, 0 ≤ w x
  f : C × ℝ → S
  cf : Continuous f
  zero : ∀ x, f (x,0) = x.val
  into : ∀ x t, 0 < t → t ≤ w x → f (x,t) ∈ A
  inj : ∀ x t y u, t ∈ Icc 0 (w x) → u ∈ Icc 0 (w y) → f (x,t) = f (y,u) → x = y ∧ t = u

structure Patch (C A : Set S) extends Strip C A where
  j : S → S
  cj : Continuous j
  ij : Injective j
  inside : ∀ y ∈ A, j y ∈ A
  tip : ∀ x : C, j x.val = f (x,w x)
  avoid : ∀ x t, 0 ≤ t → t < w x → ∀ y ∈ C ∪ A, f (x,t) ≠ j y

end Surface.Epstein
end

