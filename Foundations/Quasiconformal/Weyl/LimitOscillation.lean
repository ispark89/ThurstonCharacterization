/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.RingRegularity
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
/-! # Local uniform limits of maps with a common ring constant

The area-oscillation estimate passes to an open injective locally
uniform limit. This yields actual admissibility (a.e. differentiability,
local difference energy and hence weak partials) without assuming any
ring condition on the limit. The argument is planar and local, so
it can be used in charts of any Riemann surface. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Surface.Weyl
open Quasiconformal.Rings

variable {D : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}

/-- Uniform convergence on a compact source preserves inclusion of
its image in an open target eventually. -/
theorem eventually_mapsTo_of_uniformlyOn {s U : Set ℂ} (cp : IsCompact s)
    (cg : ContinuousOn g s) (op : IsOpen U) (h : MapsTo g s U)
    (lim : TendstoUniformlyOn f g atTop s) :
    ∀ᶠ n in atTop, MapsTo (f n) s U := by
  obtain ⟨ε,ep,inc⟩ := (cp.image_of_continuousOn cg).exists_cthickening_subset_open op h.image_subset
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε ep] with n hn
  exact fun z hz => inc (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g hz)
    (by simpa [dist_comm] using (hn z hz).le))

/-- Local uniform convergence on compacta transfers a uniform coarse
area-oscillation estimate, and the constant is unchanged. -/
theorem oscillation_of_locallyUniformLimit
    (cg : ContinuousOn g D) (og : ∀ {U : Set ℂ}, IsOpen U → U ⊆ D → IsOpen (g '' U))
    (lim : ∀ s : Set ℂ, IsCompact s → s ⊆ D → TendstoUniformlyOn f g atTop s)
    {C : ℝ} (hC : 0 < C)
    (osc : ∀ (x y : ℂ) (r : ℝ), 0 < r → closedBall x (4*r) ⊆ D → dist y x ≤ r →
      ∀ᶠ n in atTop,
        dist (f n y) (f n x)^2 ≤ C * volume.real (f n '' ball x (4*r))) :
    ∀ (x y : ℂ) (r : ℝ), 0 < r → closedBall x (4*r) ⊆ D → dist y x ≤ r →
      dist (g y) (g x)^2 ≤ C * volume.real (g '' ball x (4*r)) := by
  intro x y r rp sub hy
  have cp : IsCompact (g '' closedBall x (4*r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (cg.mono sub)
  have fin : volume (g '' ball x (4*r)) ≠ ⊤ :=
    (measure_lt_top_mono (image_mono ball_subset_closedBall) cp.measure_lt_top).ne
  have interior (z : ℂ) (hz : z ∈ ball x r) :
      dist (g z) (g x)^2 ≤ C * volume.real (g '' ball x (4*r)) := by
    let r' := (dist z x + r)/2
    have r'p : 0 < r' := by dsimp [r']; linarith [dist_nonneg (x := z) (y := x)]
    have r'lt : r' < r := by dsimp [r']; linarith [mem_ball.mp hz]
    have r'ge : dist z x ≤ r' := by dsimp [r']; linarith [mem_ball.mp hz]
    let s := closedBall x (4*r')
    have cs : IsCompact s := isCompact_closedBall _ _
    have sd : s ⊆ D := (closedBall_subset_closedBall (by linarith)).trans sub
    have inU : MapsTo g s (g '' ball x (4*r)) :=
      fun w hw => mem_image_of_mem _ (by rw [mem_ball]; linarith [mem_closedBall.mp hw])
    have ou : IsOpen (g '' ball x (4*r)) := og isOpen_ball (ball_subset_closedBall.trans sub)
    have l := lim s cs sd
    have inc := eventually_mapsTo_of_uniformlyOn cs (cg.mono sd) ou inU l
    have lx := l.tendsto_at (mem_closedBall_self (by positivity : 0 ≤ 4*r'))
    have lz := l.tendsto_at (show z ∈ s from mem_closedBall.mpr (by linarith))
    apply le_of_tendsto ((lz.dist lx).pow 2)
    filter_upwards [osc x z r' r'p sd r'ge,inc] with n hn h
    exact hn.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono ((image_mono ball_subset_closedBall).trans h.image_subset) fin) hC.le)
  have m : MapsTo (fun z => dist (g z) (g x)^2) (ball x r)
      (Iic (C * volume.real (g '' ball x (4*r)))) := interior
  have cl : closure (ball x r) = closedBall x r := closure_ball x rp.ne'
  have c : ContinuousOn (fun z => dist (g z) (g x)^2) (closure (ball x r)) := by
    rw [cl]
    exact (continuous_dist.comp_continuousOn
      ((cg.mono ((closedBall_subset_closedBall (by linarith)).trans sub)).prodMk
        continuousOn_const)).pow 2
  have yc : y ∈ closure (ball x r) := by rw [cl]; exact mem_closedBall.mpr hy
  have : NeBot (𝓝[ball x r] y) := mem_closure_iff_nhdsWithin_neBot.mp yc
  exact le_of_tendsto ((c y yc).mono subset_closure)
    ((show ∀ᶠ z in 𝓝[ball x r] y, z ∈ ball x r from self_mem_nhdsWithin).mono interior)

/-- A locally uniform open injective limit of planar ring maps at
a fixed bound is admissible on the domain. -/
theorem admissible_of_ring_limit (op : IsOpen D)
    (cg : ContinuousOn g D) (ig : InjOn g D)
    (og : ∀ {U : Set ℂ}, IsOpen U → U ⊆ D → IsOpen (g '' U))
    (lim : ∀ s : Set ℂ, IsCompact s → s ⊆ D → TendstoUniformlyOn f g atTop s)
    {K : ℝ} (one : 1 ≤ K)
    (q : ∀ᶠ n in atTop, RingOn K D (f n) ∧ ContinuousOn (f n) D ∧ InjOn (f n) D) :
    Admissible D g := by
  obtain ⟨C,cp,H⟩ := uniform_oscillation one
  exact admissible_of_osc op cg ig ⟨C,cp,oscillation_of_locallyUniformLimit cg og lim cp
    (fun x y r rp sub hy => q.mono fun n hn => H hn.1 op hn.2.1 hn.2.2 x y r rp sub hy)⟩

end Surface.Weyl
end
