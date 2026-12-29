/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.StripDeck

@[expose] public section
open Surface Surface.FiniteType
/-! # The two ends of a periodic strip

A continuous map commuting with unit translation sends a closed inner
strip into a closed inner strip by compactness of a fundamental rectangle.
Apply this to both maps of a homeomorphism. Each end then maps to one
side of the real axis and surjectivity forces opposite choices.
-/

open Set Function Complex
noncomputable section
namespace RiemannSurface.Cylinders

variable {H L : ℝ} {f g : ℂ → ℂ}

private theorem middle_bound (c : ContinuousOn f (strip H))
    (b : MapsTo f (strip H) (strip L))
    (step : ∀ z ∈ strip H, f (z+1) = f z + 1)
    {a : ℝ} (ha : 0 < a) (ah : a < H/2) :
    ∃ r : ℝ, 0 < r ∧ r < L / 2 ∧ ∀ z : ℂ, |z.im| ≤ a → |(f z).im| ≤ r := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let R := e ⁻¹' (Icc (0:ℝ) 1 ×ˢ Icc (-a) a)
  have cp : IsCompact R := e.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have sub : R ⊆ strip H := fun _ hz => lt_of_le_of_lt (abs_le.mpr hz.2) ah
  have ne : R.Nonempty := by
    refine ⟨0,?_⟩
    change (0:ℂ).re ∈ Icc (0:ℝ) 1 ∧ (0:ℂ).im ∈ Icc (-a) a
    simp [ha.le]
  have cn : ContinuousOn (fun z => |(f z).im|) R :=
    (continuous_im.comp_continuousOn (c.mono sub)).abs
  obtain ⟨w,hw,mx⟩ := cp.exists_isMaxOn ne cn
  obtain ⟨r,wr,rl⟩ := exists_between (show |(f w).im| < L/2 from b (sub hw))
  refine ⟨r,(abs_nonneg _).trans_lt wr,rl,?_⟩
  intro z hz
  have rep : z + ((-⌊z.re⌋ : ℤ) : ℂ) ∈ R := by
    change (z + ((-⌊z.re⌋ : ℤ) : ℂ)).re ∈ Icc (0:ℝ) 1 ∧
      (z + ((-⌊z.re⌋ : ℤ) : ℂ)).im ∈ Icc (-a) a
    simpa [Int.fract,sub_eq_add_neg] using
      And.intro (show Int.fract z.re ∈ Icc (0:ℝ) 1 from
        ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩) (abs_le.mp hz)
  have bound : |(f (z + ((-⌊z.re⌋ : ℤ) : ℂ))).im| ≤ |(f w).im| := mx rep
  rw [all_translations step z (lt_of_le_of_lt hz ah)] at bound
  simpa using bound.trans wr.le

private theorem no_cross {U : Set ℂ} (conn : IsPreconnected U)
    (inc : U ⊆ strip H) (c : ContinuousOn f (strip H))
    (nz : ∀ z ∈ U, (f z).im ≠ 0)
    {u v : ℂ} (hu : u ∈ U) (hv : v ∈ U)
    (lo : (f u).im ≤ 0) (hi : 0 ≤ (f v).im) : False := by
  have ct : ContinuousOn (fun z => (f z).im) U := continuous_im.comp_continuousOn (c.mono inc)
  obtain ⟨w,hw,eq⟩ := conn.intermediate_value hu hv ct (show 0 ∈ Icc (f u).im (f v).im from ⟨lo,hi⟩)
  exact nz w hw eq

/-- The two source levels near opposite ends are mapped a distance at
least `l` apart, uniformly in the real coordinate, for every `0 < l < L`. -/
theorem strip_ends {H L : ℝ} {f g : ℂ → ℂ} (hp : 0 < H) (lp : 0 < L)
    (c : ContinuousOn f (strip H)) (cg : ContinuousOn g (strip L))
    (b : BijOn f (strip H) (strip L)) (inv : LeftInvOn g f (strip H))
    (step : ∀ z ∈ strip H, f (z+1) = f z + 1) :
    ∀ l : ℝ, 0 < l → l < L → ∃ r : ℝ, 0 < r ∧ r < H / 2 ∧
      ∀ t : ℝ, r < t → t < H/2 → ∀ x : ℝ,
        l ≤ ‖f (x+t*Complex.I) - f (x-t*Complex.I)‖ := by
  have back : MapsTo g (strip L) (strip H) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := b.surjOn hw
    rwa [inv hz]
  have shift : ∀ w ∈ strip L, g (w+1) = g w + 1 := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := b.surjOn hw
    rw [← step z hz,inv hz,inv (show z+1 ∈ strip H by simpa [strip] using hz)]
  intro l hl ll
  obtain ⟨r,rp,rh,inverse⟩ := middle_bound cg back shift (half_pos hl) (by linarith)
  obtain ⟨q,qp,ql,forward⟩ := middle_bound c b.mapsTo step rp rh
  let U := imLm ⁻¹' Ioo r (H/2)
  let V := imLm ⁻¹' Ioo (-(H/2)) (-r)
  have uconn : IsPreconnected U := ((convex_Ioo _ _).linear_preimage imLm).isPreconnected
  have vconn : IsPreconnected V := ((convex_Ioo _ _).linear_preimage imLm).isPreconnected
  have usub : U ⊆ strip H := by
    intro z hz
    change r < z.im ∧ z.im < H/2 at hz
    exact abs_lt.mpr ⟨(neg_neg_of_pos (half_pos hp)).trans (rp.trans hz.1), hz.2⟩
  have vsub : V ⊆ strip H := by
    intro z hz
    change -(H/2) < z.im ∧ z.im < -r at hz
    exact abs_lt.mpr ⟨hz.1, hz.2.trans ((neg_neg_of_pos rp).trans (half_pos hp))⟩
  have away (z : ℂ) (hz : z ∈ U ∨ z ∈ V) : l/2 < |(f z).im| := by
    by_contra! le
    have bound := inverse _ le
    rw [inv (hz.elim (@usub z) (@vsub z))] at bound
    have ht := abs_le.mp bound
    change (r < z.im ∧ z.im < H/2) ∨ (-(H/2) < z.im ∧ z.im < -r) at hz
    rcases hz with h|h <;> linarith
  have nz (z : ℂ) (hz : z ∈ U ∨ z ∈ V) : (f z).im ≠ 0 :=
    abs_pos.mp ((half_pos hl).trans (away z hz))
  have u := @no_cross H f U uconn usub c (fun z h => nz z (.inl h))
  have v := @no_cross H f V vconn vsub c (fun z h => nz z (.inr h))
  have hit (a : ℝ) (ha : q < |a|) (al : |a| < L/2) :
      ∃ z : ℂ, (z ∈ U ∨ z ∈ V) ∧ (f z).im = a := by
    obtain ⟨z,hz,e⟩ := b.surjOn (show (a:ℂ)*I ∈ strip L by simpa [strip] using al)
    have im : (f z).im = a := by simp [e]
    have far : r < |z.im| := by
      by_contra! le
      exact ha.not_ge (im ▸ forward z le)
    refine ⟨z,?_,im⟩
    change (r < z.im ∧ z.im < H/2) ∨ (-(H/2) < z.im ∧ z.im < -r)
    have hz' := abs_lt.mp (show |z.im| < H/2 from hz)
    rcases lt_abs.mp far with h|h
    · exact .inl ⟨h,hz'.2⟩
    · exact .inr ⟨hz'.1,by linarith⟩
  let a := (q + L/2) / 2
  have qa := left_lt_add_div_two.mpr ql
  have al := add_div_two_lt_right.mpr ql
  have ap : 0 < a := half_pos (add_pos qp (half_pos lp))
  obtain ⟨p,pm,pe⟩ := hit a (by rwa [abs_of_pos ap]) (by rwa [abs_of_pos ap])
  obtain ⟨n,nm,ne⟩ := hit (-a) (by rwa [abs_neg,abs_of_pos ap]) (by rwa [abs_neg,abs_of_pos ap])
  have pg : 0 ≤ (f p).im := by linarith
  have ng : (f n).im ≤ 0 := by linarith
  refine ⟨r,rp,rh,?_⟩
  intro t rt th x
  let j : ℂ := x + t*I
  let k : ℂ := x - t*I
  have jm : j ∈ U := by change r < j.im ∧ j.im < H/2; simp [j,rt,th]
  have km : k ∈ V := by change -(H/2) < k.im ∧ k.im < -r; simp [k,rt,th]
  have pos : 0 < (f j).im ∨ 0 < (f k).im := by
    rcases pm with h|h
    · exact .inl (lt_of_not_ge (fun e => u jm h e pg))
    · exact .inr (lt_of_not_ge (fun e => v km h e pg))
  have neg : (f j).im < 0 ∨ (f k).im < 0 := by
    rcases nm with h|h
    · exact .inl (lt_of_not_ge (fun e => u h jm ng e))
    · exact .inr (lt_of_not_ge (fun e => v h km ng e))
  apply le_trans _ (Complex.abs_im_le_norm (f j - f k))
  rw [sub_im]
  have fj := away j (.inl jm)
  have fk := away k (.inr km)
  rcases pos with jpos|kpos
  · have kneg := neg.resolve_left (not_lt_of_ge jpos.le)
    rw [abs_of_pos jpos] at fj
    rw [abs_of_neg kneg] at fk
    exact (show l ≤ (f j).im - (f k).im by linarith).trans (le_abs_self _)
  · have jneg := neg.resolve_right (not_lt_of_ge kpos.le)
    rw [abs_of_neg jneg] at fj
    rw [abs_of_pos kpos] at fk
    exact (show l ≤ -((f j).im - (f k).im) by linarith).trans (neg_le_abs _)

end RiemannSurface.Cylinders
end
