/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import all Mathlib.Analysis.Complex.RiemannMapping
open Set Metric
namespace Uniformization.Perron
public theorem bounded_image {U : Set ℂ} (o : IsOpen U) (c : IsSimplyConnected U)
    (u : U ≠ univ) : ∃ f : ℂ → ℂ, MapsTo f U (ball 0 1) ∧ InjOn f U ∧
      ∀ z ∈ U, deriv f z ≠ 0 :=
  Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero o c u
end Uniformization.Perron
