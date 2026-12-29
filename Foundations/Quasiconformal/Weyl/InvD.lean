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
