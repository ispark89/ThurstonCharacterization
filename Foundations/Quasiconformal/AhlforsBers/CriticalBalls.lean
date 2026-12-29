/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.BadSeries
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Vitali

@[expose] public section
/-! # Vitali selection of Calderón–Zygmund critical disks

A nonnegative integrable density admits countably many disjoint
critical core disks, with controlled averages on their fixed
enlargements. The enlargement by four covers the high-value set a.e.
This is the geometric selection step before building disjoint cells. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

def diskMass (h : ℂ → ℝ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ z in closedBall c r, h z

def CriticalDisk (h : ℂ → ℝ) (ℓ : ℝ) (p : ℂ × ℝ) : Prop :=
  0 < p.2 ∧ ℓ * (Real.pi*p.2^2) < diskMass h p.1 p.2 ∧
    ∀ s ≥ 2*p.2, diskMass h p.1 s ≤ ℓ * (Real.pi*s^2)

theorem closedBall_real_volume (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (closedBall c r) = Real.pi*r^2 := by
  rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm,NNReal.coe_real_pi]

theorem high_disk_radius_bound {h : ℂ → ℝ} (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {c : ℂ} {r : ℝ}
    (hr : ℓ*(Real.pi*r^2) < diskMass h c r) :
    r ≤ 1 + (∫ z, h z)/(ℓ*Real.pi) := by
  let I := ∫ z, h z
  have hI : 0 ≤ I := integral_nonneg hn
  have hp : 0 < ℓ*Real.pi := mul_pos hℓ Real.pi_pos
  have im : diskMass h c r ≤ I :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hn) hi
  by_contra! neg
  have hr1 : 1 < r := by linarith [div_nonneg hI hp.le]
  have h2 : I < (ℓ*Real.pi)*r := by
    have a : I/(ℓ*Real.pi) < r := by linarith
    exact (div_lt_iff₀ hp).mp a |>.trans_eq (mul_comm _ _)
  have h3 : (ℓ*Real.pi)*r ≤ ℓ*(Real.pi*r^2) := by
    have a : r ≤ r^2 := by nlinarith
    calc
      _ ≤ (ℓ*Real.pi)*r^2 := mul_le_mul_of_nonneg_left a hp.le
      _ = _ := by ring
  exact (not_lt_of_ge (hr.le.trans im)) (h2.trans_le h3)

theorem exists_criticalDisk {h : ℂ → ℝ} (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℂ)
    (hex : ∃ r > 0, ℓ*(Real.pi*r^2) < diskMass h c r) :
    ∃ r, CriticalDisk h ℓ (c,r) := by
  let S : Set ℝ := {r | 0 < r ∧ ℓ*(Real.pi*r^2) < diskMass h c r}
  have ne : S.Nonempty := by exact hex
  have bd : BddAbove S := ⟨1+(∫ z, h z)/(ℓ*Real.pi),fun r hr => high_disk_radius_bound hn hi hℓ hr.2⟩
  have pos : 0 < sSup S := by
    obtain ⟨r,hr⟩ := ne
    exact hr.1.trans_le (le_csSup bd hr)
  obtain ⟨r,hr,lo⟩ := exists_lt_of_lt_csSup ne (show sSup S/2 < sSup S by linarith)
  refine ⟨r,hr.1,hr.2,?_⟩
  intro s hs
  by_contra! neg
  have hmem : s ∈ S := ⟨by linarith [hr.1],neg⟩
  have le := le_csSup bd hmem
  linarith

/-- Lebesgue differentiation supplies a critical disk at almost every
point above the threshold. This uses mathlib's Besicovitch family. -/
theorem ae_exists_criticalDisk {h : ℂ → ℝ} (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ c : ℂ, ℓ < h c → ∃ r, CriticalDisk h ℓ (c,r) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℂ)).ae_tendsto_average hi.locallyIntegrable] with c hc
  intro hlt
  have lim := hc.comp (Besicovitch.tendsto_filterAt (volume : Measure ℂ) c)
  obtain ⟨r,hr,ha⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi (0:ℝ) from self_mem_nhdsWithin).and
    ((tendsto_order.1 lim).1 ℓ hlt)).exists
  have hp : 0 < r := hr
  apply exists_criticalDisk hn hi hℓ c
  refine ⟨r,hp,?_⟩
  dsimp only [Function.comp_apply] at ha
  rw [setAverage_eq, closedBall_real_volume c hp.le,smul_eq_mul,← div_eq_inv_mul] at ha
  exact (lt_div_iff₀ (by positivity)).mp ha

/-- A countable disjoint family of critical closed core disks whose
fourfold enlargements cover the high-value set up to measure zero.
Every disk of radius at least twice its core radius has average at
most ℓ. No dyadic-grid construction is needed. -/
theorem exists_critical_disk_cover {h : ℂ → ℝ} (hn : ∀ z, 0 ≤ h z) (hi : Integrable h)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ u : Set (ℂ × ℝ), u.Countable ∧ (∀ a ∈ u, CriticalDisk h ℓ a) ∧
      u.PairwiseDisjoint (fun a => closedBall a.1 a.2) ∧
      (∀ᵐ x : ℂ, ℓ < h x → ∃ a ∈ u, x ∈ closedBall a.1 (4*a.2)) := by
  let T := {a : ℂ × ℝ | CriticalDisk h ℓ a}
  have bound (a : ℂ × ℝ) (ha : a ∈ T) : a.2 ≤ 1+(∫ z, h z)/(ℓ*Real.pi) :=
    high_disk_radius_bound hn hi hℓ ha.2.1
  obtain ⟨u,sub,disj,cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    T Prod.fst Prod.snd _ bound 4 (by norm_num)
  have each (a : ℂ × ℝ) (ha : a ∈ u) : CriticalDisk h ℓ a := sub ha
  have ct := disj.countable_of_nonempty_interior fun a ha =>
    (nonempty_ball.mpr (each a ha).1).mono ball_subset_interior_closedBall
  refine ⟨u,ct,each,disj,?_⟩
  filter_upwards [ae_exists_criticalDisk hn hi hℓ] with x hx hlt
  obtain ⟨r,hr⟩ := hx hlt
  obtain ⟨a,ha,he⟩ := cov (x,r) hr
  exact ⟨a,ha,he (mem_closedBall_self hr.1.le)⟩

end Quasiconformal.AhlforsBers
end
