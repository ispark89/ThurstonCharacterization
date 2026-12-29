/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeakParts

@[expose] public section
/-! # Weak derivatives on an open subset of the complex plane -/
open Set MeasureTheory Complex
namespace Surface.Weyl

def LocalL2 (D : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ s : Set ℂ, IsCompact s → s ⊆ D → MemLp u 2 (volume.restrict s)

def IsWeakPartial (D : Set ℂ) (u : ℂ → ℂ) (a : ℂ) (v : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∫ z in D, u z * fderiv ℝ φ z a) = -(∫ z in D, v z * φ z)

structure Sobolev (D : Set ℂ) (u X Y : ℂ → ℂ) : Prop where
  value : LocalL2 D u
  dx : LocalL2 D X
  dy : LocalL2 D Y
  weakX : IsWeakPartial D u 1 X
  weakY : IsWeakPartial D u I Y

theorem Admissible.sobolev {D : Set ℂ} {f : ℂ → ℂ} (op : IsOpen D) (hf : Admissible D f) :
    Sobolev D f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z I) := by
  refine ⟨fun s cp sub => 
    (square_iff ((hf.1.mono sub).aestronglyMeasurable cp.measurableSet)).mpr
      (((hf.1.mono sub).norm.pow 2).integrableOn_compact cp),
    fun _ cp sub => hf.memLp op cp sub norm_one, fun _ cp sub => hf.memLp op cp sub norm_I,
    fun φ hp cp sub => (hf.partial_parts op φ hp cp sub norm_one).2.2,
    fun φ hp cp sub => (hf.partial_parts op φ hp cp sub norm_I).2.2⟩

end Surface.Weyl
