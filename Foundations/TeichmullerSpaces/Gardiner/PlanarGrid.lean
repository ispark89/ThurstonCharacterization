/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothingPatches

/-!
# A uniformly coloured disk cover

Take the lower left corners of squares of side `ρ/4`. Their open disks of
radius `ρ/2` cover the plane. Colour by the two grid coordinates modulo ten
to separate the larger, closed disks of radius `ρ` within each colour.
-/

@[expose] public section
open Set Metric
noncomputable section
namespace Teichmuller.Gardiner

private def gridResidue (m : ℤ) : Fin 10 := ⟨(m % 10).toNat, by omega⟩

private def gridColour (a : ℤ × ℤ) : Fin 100 :=
  finProdFinEquiv (gridResidue a.1, gridResidue a.2)

private def gridCorner (s : ℝ) (a : ℤ × ℤ) : ℂ :=
  ⟨a.1 * s, a.2 * s⟩

private def gridIndex (s : ℝ) (x : ℂ) : ℤ × ℤ :=
  (⌊x.re / s⌋, ⌊x.im / s⌋)

private lemma grid_nearest_corner {s : ℝ} (hs : 0 < s) (x : ℂ) :
    dist x (gridCorner s (gridIndex s x)) < (4*s)/2 := by
  have coord (t : ℝ) : |t - (⌊t / s⌋ : ℝ) * s| < s := by
    have lo := (le_div_iff₀ hs).mp (Int.floor_le (t / s))
    have hi := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (t / s))
    rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re, Complex.sub_im]
  change |x.re - (⌊x.re / s⌋ : ℝ) * s| + |x.im - (⌊x.im / s⌋ : ℝ) * s| < _
  linarith [coord x.re, coord x.im]

private lemma grid_separation {s : ℝ} (hs : 0 < s) {a b : ℤ × ℤ}
    (he : gridColour a = gridColour b) (hne : gridCorner s a ≠ gridCorner s b) :
    2 * (4*s) < dist (gridCorner s a) (gridCorner s b) := by
  have coord {m n : ℤ} (hc : gridResidue m = gridResidue n) (hn : m ≠ n) :
      2 * (4*s) < |(m : ℝ) * s - (n : ℝ) * s| := by
    have eq : (m % 10).toNat = (n % 10).toNat := congrArg Fin.val hc
    have ge : (10 : ℤ) ≤ |m - n| := by rw [le_abs]; omega
    have ge' : (10 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by exact_mod_cast ge
    rw [← sub_mul, abs_mul, abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_right ge' hs.le]
  have eq := (finProdFinEquiv (m := 10) (n := 10)).injective he
  rw [dist_eq_norm]
  by_cases h : a.1 = b.1
  · have hi : a.2 ≠ b.2 := fun e => hne (congrArg (gridCorner s) (Prod.ext h e))
    apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im]
    exact coord (congrArg Prod.snd eq) hi
  · apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re]
    exact coord (congrArg Prod.fst eq) h

/-- Cover the concentric half disk by finitely many half-size disks at an
arbitrarily small common scale. Each full-size disk stays in the given disk,
and full-size disks belonging to one colour are strictly separated. -/
theorem planar_grid_cover (z : ℂ) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    ∃ (ρ : ℝ) (G : Fin 100 → Finset ℂ), 0 < ρ ∧ ρ < δ ∧
      (∀ i, ∀ w ∈ G i, closedBall w ρ ⊆ closedBall z r) ∧
      (∀ i, ∀ w ∈ G i, ∀ v ∈ G i, w ≠ v → 2*ρ < dist w v) ∧
      ∀ x ∈ closedBall z (r/2), ∃ i, ∃ w ∈ G i, x ∈ closedBall w (ρ/2) := by
  classical
  let s := min (r/16) (δ/8)
  have hs : 0 < s := by unfold s; positivity
  have sr : s ≤ r/16 := min_le_left _ _
  have sd : s ≤ δ/8 := min_le_right _ _
  let D := closedBall z (r/2)
  let center (x : D) := gridCorner s (gridIndex s x.val)
  let colour (x : D) := gridColour (gridIndex s x.val)
  let B (x : D) := ball (center x) (4*s/2)
  have cov : D ⊆ ⋃ x : D, B x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball.mpr (grid_nearest_corner hs x)⟩
  obtain ⟨T,hT⟩ := (isCompact_closedBall z (r/2)).elim_finite_subcover B
    (fun _ => isOpen_ball) cov
  let G (i : Fin 100) := (T.filter (fun x => colour x = i)).image center
  refine ⟨4*s,G,by positivity,by linarith,?_,?_,?_⟩
  · intro i w hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
    intro p hp
    have near : dist (center x) x.val < 4*s/2 := by
      rw [dist_comm]
      exact grid_nearest_corner hs x.val
    apply mem_closedBall.mpr
    linarith [dist_triangle p (center x) x.val, dist_triangle p x.val z,
      mem_closedBall.mp hp, mem_closedBall.mp x.property]
  · intro i w hw v hv hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have he : colour x = colour y :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    exact grid_separation hs he hn
  · intro x hx
    obtain ⟨a,ha,hit⟩ := mem_iUnion₂.mp (hT hx)
    exact ⟨colour a,center a,Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩,rfl⟩,ball_subset_closedBall hit⟩

end Teichmuller.Gardiner
