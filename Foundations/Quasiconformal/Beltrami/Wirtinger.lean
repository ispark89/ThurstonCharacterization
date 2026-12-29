module
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
/-! # Wirtinger coefficients of a real differential on the complex plane -/
noncomputable section
namespace Surface.Beltrami

/-- Complex-linear coefficient of the real differential. -/
def dz (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - Complex.I * L Complex.I) / 2

/-- Complex-antilinear coefficient of the real differential. -/
def dbar (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + Complex.I * L Complex.I) / 2

end Surface.Beltrami
end
