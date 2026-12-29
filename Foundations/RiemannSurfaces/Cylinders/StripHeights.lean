/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.StripEnds
public import Foundations.Quasiconformal.Weyl.StripEnergy
public import Foundations.RiemannSurfaces.Cylinders.StripBound

@[expose] public section
open Surface Surface.FiniteType
/-! # Two-sided height comparison for a periodic strip homeomorphism

The horizontal displacement is one by equivariance. The vertical
displacement is uniformly at least any prescribed length below the
target height if the source rectangle is tall enough.
-/

open Set Function Complex MeasureTheory Filter Topology
noncomputable section
namespace RiemannSurface.Cylinders

/-- Directional energy estimates on inner rectangles give both modulus
bounds from the differential inequality on the forward map. -/
theorem strip_heights {H L k : ℝ} {f g : ℂ → ℂ} (hp : 0 < H) (lp : 0 < L)
    (c : Weyl.Admissible (strip H) f) (cg : ContinuousOn g (strip L))
    (b : BijOn f (strip H) (strip L)) (inv : LeftInvOn g f (strip H))
    (step : ∀ z ∈ strip H, f (z+1) = f z + 1)
    (kn : 0 ≤ k) (kl : k < 1)
    (bd : ∀ᵐ z : ℂ, z ∈ strip H →
      ‖Beltrami.dbar (fderiv ℝ f z)‖ ≤ k * ‖Beltrami.dz (fderiv ℝ f z)‖) :
    H ≤ ((1+k)/(1-k))*L ∧ L ≤ ((1+k)/(1-k))*H := by
  let K := (1+k)/(1-k)
  have kp : 0 ≤ K := div_nonneg (by positivity) (sub_nonneg.mpr kl.le)
  have op : IsOpen (strip H) := isOpen_lt continuous_im.abs continuous_const
  let R (t : ℝ) := {z : ℂ | z.re ∈ Ioo 0 1 ∧ z.im ∈ Ioo (-t) t}
  have inside {t : ℝ} (th : t < H/2) (z : ℂ) (_ : z.re ∈ Icc 0 1)
      (hy : z.im ∈ Icc (-t) t) : z ∈ strip H := lt_of_le_of_lt (abs_le.mpr hy) th
  have inc {t : ℝ} (th : t < H/2) : R t ⊆ unitRect H := fun _ hz =>
    ⟨(abs_lt.mpr hz.2).trans th, hz.1⟩
  constructor
  · apply le_of_tendsto (show Tendsto (fun h : ℝ => h) (𝓝[<] H) (𝓝 H) from nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT hp] with h hh
    have th : h/2 < H/2 := div_lt_div_of_pos_right hh.2 (by norm_num)
    have tp := half_pos hh.1
    have horiz (y : ℝ) (hy : y ∈ Ioo (-(h/2)) (h/2)) :
        1 ≤ ‖f (((1:ℝ):ℂ) + y * I) - f (((0:ℝ):ℂ) + y * I)‖ := by
      have mem : (y : ℂ)*I ∈ strip H := by
        simpa [strip] using (abs_lt.mpr hy).trans th
      rw [ofReal_one,ofReal_zero,zero_add,add_comm,step _ mem,add_sub_cancel_left,norm_one]
    have down := Weyl.horizontal_energy op c zero_lt_one ((neg_neg_of_pos tp).trans tp)
      zero_lt_one (inside th) horiz
    have up := directional_upper hp lp c.1 b step c.2.1 kn kl bd (inc th) 1 norm_one
    unfold R at up
    simp only [one_pow,sub_zero,one_mul] at down
    linarith only [down,up]
  · change L ≤ K*H
    apply le_of_mul_le_mul_right _ lp
    rw [← sq, mul_assoc K H L, mul_left_comm K H L]
    have lim : Tendsto (fun l : ℝ => l^2) (𝓝[<] L) (𝓝 (L^2)) :=
      (show Tendsto (fun l : ℝ => l) (𝓝[<] L) (𝓝 L) from nhdsWithin_le_nhds).pow 2
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT lp] with l hl
    obtain ⟨r,rp,rh,ends⟩ := strip_ends hp lp c.1 cg b inv step l hl.1 hl.2
    obtain ⟨t,rt,th⟩ := exists_between rh
    have tp := rp.trans rt
    have vert (x : ℝ) (_ : x ∈ Ioo (0:ℝ) 1) :
        l ≤ ‖f (x + t*I) - f (x + ((-t:ℝ):ℂ)*I)‖ := by
      rw [ofReal_neg,neg_mul,← sub_eq_add_neg]
      exact ends t rt th x
    have down := Weyl.vertical_energy op c zero_lt_one ((neg_neg_of_pos tp).trans tp)
      hl.1 (inside th) vert
    rw [sub_zero,mul_one] at down
    have up := directional_upper hp lp c.1 b step c.2.1 kn kl bd (inc th) I norm_I
    exact down.trans ((mul_le_mul_of_nonneg_left up (by linarith : 0 ≤ t - -t)).trans
      (mul_le_mul_of_nonneg_right (by linarith : t - -t ≤ H) (mul_nonneg kp lp.le)))

end RiemannSurface.Cylinders
end
