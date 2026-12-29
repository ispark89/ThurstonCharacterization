/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.Marcinkiewicz

@[expose] public section
/-! # Bilinear symmetry of the concrete Beurling transform
We use the even Fourier symbol on the dense range of Schwartz ∂̄
and the exact bilinear Fourier identity, then extend by continuity. -/
open MeasureTheory Set Filter Topology Complex SchwartzMap
open scoped ENNReal FourierTransform ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem bilinearL2_comm (f g : PlaneLp 2) : bilinearL2 f g = bilinearL2 g f := by
  rw [bilinearL2_integral,bilinearL2_integral]
  congr 1
  funext z
  exact mul_comm _ _

theorem schwartz_beurling_pair_symmetry (f g : 𝓢(ℂ,ℂ)) :
    (∫ z : ℂ, schwartzDz f z * schwartzDbar g z) =
      ∫ z : ℂ, schwartzDbar f z * schwartzDz g z := by
  have L := SchwartzMap.integral_fourier_mul_eq (schwartzDz f) (𝓕⁻ (schwartzDbar g))
  have R := SchwartzMap.integral_fourier_mul_eq (schwartzDbar f) (𝓕⁻ (schwartzDz g))
  rw [FourierTransform.fourier_fourierInv_eq] at L R
  rw [← L,← R]
  congr 1
  funext z
  rw [SchwartzMap.fourierInv_apply_eq,SchwartzMap.fourierInv_apply_eq]
  change (𝓕 (schwartzDz f)) z * (𝓕 (schwartzDbar g)) (-z) =
    (𝓕 (schwartzDbar f)) z * (𝓕 (schwartzDz g)) (-z)
  rw [fourier_schwartzDz,fourier_schwartzDbar,fourier_schwartzDbar,fourier_schwartzDz]
  simp only [map_neg]
  ring

theorem beurling_pair_symmetry_dense (f g : 𝓢(ℂ,ℂ)) :
    bilinearL2 (beurlingL2 (dbarLpLinear f)) (dbarLpLinear g) =
      bilinearL2 (dbarLpLinear f) (beurlingL2 (dbarLpLinear g)) := by
  rw [dbarLpLinear_apply,dbarLpLinear_apply,beurling_schwartz,beurling_schwartz,
    bilinearL2_integral,bilinearL2_integral]
  have L : (∫ z : ℂ, ((schwartzDz f).toLp 2 volume) z * ((schwartzDbar g).toLp 2 volume) z) =
      ∫ z : ℂ, schwartzDz f z * schwartzDbar g z := by
    apply integral_congr_ae
    filter_upwards [(schwartzDz f).coeFn_toLp (p := 2) (by norm_num) volume,
      (schwartzDbar g).coeFn_toLp (p := 2) (by norm_num) volume] with z a b
    rw [a,b]
  have R : (∫ z : ℂ, ((schwartzDbar f).toLp 2 volume) z * ((schwartzDz g).toLp 2 volume) z) =
      ∫ z : ℂ, schwartzDbar f z * schwartzDz g z := by
    apply integral_congr_ae
    filter_upwards [(schwartzDbar f).coeFn_toLp (p := 2) (by norm_num) volume,
      (schwartzDz g).coeFn_toLp (p := 2) (by norm_num) volume] with z a b
    rw [a,b]
  rw [L,R]
  exact schwartz_beurling_pair_symmetry f g

theorem beurling_pair_symmetry_one_dense (f : 𝓢(ℂ,ℂ)) (g : PlaneLp 2) :
    bilinearL2 (beurlingL2 (dbarLpLinear f)) g =
      bilinearL2 (dbarLpLinear f) (beurlingL2 g) := by
  let L := bilinearL2 (beurlingL2 (dbarLpLinear f))
  let R := (bilinearL2 (dbarLpLinear f)).comp beurlingL2
  have eq : (L : PlaneLp 2 → ℂ) = R := by
    apply denseRange_dbarLpLinear.equalizer L.continuous R.continuous
    funext h
    exact beurling_pair_symmetry_dense f h
  exact congr_fun eq g

theorem beurling_pair_symmetry (f g : PlaneLp 2) :
    bilinearL2 (beurlingL2 f) g = bilinearL2 f (beurlingL2 g) := by
  let L := (bilinearL2 g).comp beurlingL2
  let R := bilinearL2 (beurlingL2 g)
  have eq : (L : PlaneLp 2 → ℂ) = R := by
    apply denseRange_dbarLpLinear.equalizer L.continuous R.continuous
    funext h
    change bilinearL2 g (beurlingL2 (dbarLpLinear h)) =
      bilinearL2 (beurlingL2 g) (dbarLpLinear h)
    rw [bilinearL2_comm g,bilinearL2_comm (beurlingL2 g)]
    exact beurling_pair_symmetry_one_dense h g
  rw [bilinearL2_comm (beurlingL2 f),bilinearL2_comm f]
  exact congr_fun eq f

theorem beurling_integral_symmetry (f g : PlaneLp 2) :
    (∫ z : ℂ, beurlingL2 f z * g z) = ∫ z : ℂ, f z * beurlingL2 g z := by
  rw [← bilinearL2_integral,← bilinearL2_integral,beurling_pair_symmetry]

end Quasiconformal.AhlforsBers
end
