/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeylJacobian

@[expose] public section
/-! # Inverse differential in Wirtinger coordinates -/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace Surface.Weyl

/-- The inverse real-linear map, extended by zero on singular differentials. -/
def invD (L : ℂ →L[ℝ] ℂ) (a : ℂ) : ℂ :=
  (conj (Beltrami.dz L) * a - Beltrami.dbar L * conj a) / (jac L : ℂ)

end Surface.Weyl
end
