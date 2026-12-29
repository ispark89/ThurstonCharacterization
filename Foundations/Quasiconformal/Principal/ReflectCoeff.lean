/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SphereMRMT
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
open MeasureTheory Set Filter Topology Complex Function
open scoped ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface Surface.Beltrami

namespace Reflection

/-- The lower half of a vertical period, with zero seam values. -/
def panel (H : ℝ) (m : ℂ → ℂ) (x y : ℝ) :=
  if Int.fract y ∈ Ioo 0 (1/2 : ℝ)
  then m ((x : ℂ) + ↑(2*H*Int.fract y - H/2) * I)
  else 0

def doubled (H : ℝ) (m : ℂ → ℂ) (x y : ℝ) :=
  panel H m x y + conj (panel H m x (-y))

def tile (H : ℝ) (m : ℂ → ℂ) (z : ℂ) :=
  doubled H m z.re ((z.im + H/2)/(2*H))

variable {H k : ℝ} {m : ℂ → ℂ}

theorem panel_measurable (me : Measurable m) (H : ℝ) {t : ℂ → ℝ} (ht : Measurable t) :
    Measurable (fun z : ℂ => panel H m z.re (t z)) := by
  unfold panel
  apply Measurable.ite (ht.fract measurableSet_Ioo) _ measurable_const
  apply me.comp
  fun_prop

theorem tile_measurable (me : Measurable m) (H : ℝ) : Measurable (tile H m) := by
  have mt : Measurable (fun z : ℂ => (z.im + H/2)/(2*H)) := by fun_prop
  exact (panel_measurable me H mt).add (continuous_conj.measurable.comp
    (panel_measurable me H mt.neg))

theorem opposite {y : ℝ} (h : Int.fract y ∈ Ioo 0 (1/2 : ℝ)) :
    Int.fract (-y) ∉ Ioo 0 (1/2 : ℝ) := by
  rw [Int.fract_neg h.1.ne']
  exact fun e => by linarith [h.2,e.2]

theorem tile_bound (kn : 0 ≤ k) (bd : ∀ z, ‖m z‖ ≤ k) (H : ℝ) (z : ℂ) :
    ‖tile H m z‖ ≤ k := by
  have bp (x y : ℝ) : ‖panel H m x y‖ ≤ k := by
    unfold panel
    split
    · exact bd _
    · rwa [norm_zero]
  unfold tile doubled
  generalize ((z.im + H/2)/(2*H)) = y
  by_cases h : Int.fract y ∈ Ioo 0 (1/2 : ℝ)
  · rw [show panel H m z.re (-y) = 0 by exact ite_eq_right (opposite h), map_zero,add_zero]
    exact bp _ _
  rw [show panel H m z.re y = 0 by exact ite_eq_right h,zero_add,norm_conj]
  exact bp _ _

theorem panel_step (hp : 0 < H) (per : ∀ z ∈ strip H, m (z+1) = m z) (x y : ℝ) :
    panel H m (x+1) y = panel H m x y := by
  unfold panel
  split
  next h =>
    have mem : (x : ℂ) + ↑(2*H*Int.fract y - H/2) * I ∈ strip H := by
      simp [strip]
      exact abs_lt.mpr ⟨by nlinarith [h.1],by nlinarith [h.2]⟩
    rw [ofReal_add,ofReal_one,add_right_comm,per _ mem]
  · rfl

theorem tile_step (hp : 0 < H) (per : ∀ z ∈ strip H, m (z+1) = m z) (z : ℂ) :
    tile H m (z+1) = tile H m z := by
  simp only [tile,doubled,add_re,one_re,add_im,one_im,add_zero,panel_step hp per]

theorem tile_eq (hp : 0 < H) (m : ℂ → ℂ) {z : ℂ} (hz : z ∈ strip H) :
    tile H m z = m z := by
  let y := (z.im + H/2)/(2*H)
  have pos : 0 < 2*H := by positivity
  have hx := abs_lt.mp (show |z.im| < H/2 from hz)
  have yl : 0 < y := div_pos (by linarith) pos
  have yr : y < 1/2 := (div_lt_iff₀ pos).mpr (by linarith)
  have ey : Int.fract y = y := Int.fract_eq_self.mpr ⟨yl.le,by linarith⟩
  have hy : Int.fract y ∈ Ioo 0 (1/2 : ℝ) := ey.symm ▸ (show y ∈ Ioo 0 (1/2 : ℝ) from ⟨yl,yr⟩)
  change panel H m z.re y + conj (panel H m z.re (-y)) = m z
  unfold panel
  rw [ite_eq_left hy,ite_eq_right (opposite hy),map_zero,add_zero,ey,
    show 2 * H * y - H/2 = z.im by unfold y; rw [mul_div_cancel₀ _ pos.ne']; ring,
    re_add_im]

theorem doubled_conj (H : ℝ) (m : ℂ → ℂ) (x y : ℝ) :
    doubled H m x (-y) = conj (doubled H m x y) := by
  simp [doubled,add_comm]

theorem doubled_period (H : ℝ) (m : ℂ → ℂ) (x y : ℝ) :
    doubled H m x (y + 1) = doubled H m x y := by
  simp only [doubled,panel,Int.fract_add_one,show -(y+1) = -y - 1 by ring,Int.fract_sub_one]

theorem tile_top (hp : 0 < H) (m : ℂ → ℂ) (z : ℂ) :
    tile H m (conj z + H * I) = conj (tile H m z) := by
  have t : (-z.im + H + H/2)/(2*H) = -((z.im+H/2)/(2*H)) + 1 := by
    field_simp
    ring
  simp [tile,t,doubled_period,doubled_conj]

theorem tile_bottom (H : ℝ) (m : ℂ → ℂ) (z : ℂ) :
    tile H m (conj z - H * I) = conj (tile H m z) := by
  have t : (-z.im - H + H/2)/(2*H) = -((z.im+H/2)/(2*H)) := by ring
  simp [tile,t,doubled_conj]

end Reflection

open Reflection in
/-- Extend a bounded periodic strip coefficient by successive reflections.
The two seam reflections act by conjugation, and the horizontal period is preserved. -/
theorem reflect_coeff {H k : ℝ} (hp : 0 < H) (kn : 0 ≤ k) {m : ℂ → ℂ}
    (me : Measurable m) (bd : ∀ z, ‖m z‖ ≤ k) (per : ∀ z ∈ strip H, m (z+1) = m z) :
    ∃ ν : Coeff, ‖ν‖ ≤ k ∧ (∀ᵐ z : ℂ, z ∈ strip H → ν z = m z) ∧
      (∀ᵐ z : ℂ, ν (z+1) = ν z) ∧
      (∀ᵐ z : ℂ, ν (conj z + H * I) = conj (ν z)) ∧
      (∀ᵐ z : ℂ, ν (conj z - H * I) = conj (ν z)) := by
  have mem := memLp_top_of_bound (μ := volume) (tile_measurable me H).aestronglyMeasurable
    k (ae_of_all volume (tile_bound kn bd H))
  let ν : Coeff := mem.toLp (tile H m)
  have eq : ⇑ν =ᵐ[volume] tile H m := mem.coeFn_toLp
  have shift (w : ℂ) := (measurePreserving_add_right (volume : Measure ℂ) w)
  have ref (w : ℂ) : ∀ᵐ z : ℂ, ν (conj z + w) = tile H m (conj z + w) :=
    ((shift w).comp conjLIE.measurePreserving).quasiMeasurePreserving.ae_eq_comp eq
  refine ⟨ν,?_,?_,?_,?_,?_⟩
  · apply Lp.norm_le_of_ae_bound_top kn
    filter_upwards [eq] with z e
    exact e ▸ tile_bound kn bd H z
  · filter_upwards [eq] with z e hz
    exact e.trans (tile_eq hp m hz)
  · filter_upwards [eq,(shift 1).quasiMeasurePreserving.ae_eq_comp eq] with z e p
    exact p.trans ((tile_step hp per z).trans e.symm)
  · filter_upwards [eq,ref (H*I)] with z e p
    rw [e,p,tile_top hp]
  · filter_upwards [eq,ref (-(H*I))] with z e p
    rw [e,sub_eq_add_neg,p,← sub_eq_add_neg,tile_bottom]
end Quasiconformal.AhlforsBers
end
