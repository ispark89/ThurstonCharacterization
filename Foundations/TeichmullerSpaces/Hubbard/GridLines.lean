/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ShorteningGrid
public import Foundations.TeichmullerSpaces.Hubbard.PeriodicShortening

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

namespace ReturnBox
open Grid
variable (R : ReturnBox q J) {y : ℝ} {A : Set X} (B : ShorteningData X)

theorem grid_row (hy : y ∈ R.base)
    (inside : ∀ s, (R.row y hy s).val ∈ A)
    (ch : ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
      ∀ z ∈ D, f z ∈ A → ∃ U ∈ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U, u.im = v.im →
      B.d (f u) (f v) = |v.re-u.re| ∧ B.mid (f u) (f v) = f ((u+v)/2)) :
    ∃ δ > 0, ∀ N : ℕ, 2 ≤ N → 2/(N:ℝ) < δ →
      let p := fun i => (R.row y hy (pt N i)).val
      B.len N p = R.T ∧ B.straight N p ∧
        (R.cylinder = true → B.mid (p (N-1)) (p 1) = p 0) := by
  let z := fun t : ℝ => xy (R.T*t) y
  let w := fun s : unitInterval => z s.val
  have cz : Continuous z := by unfold z xy; fun_prop
  have cw : Continuous w := cz.comp continuous_subtypeVal
  have wz : w 0 = xy 0 y := by simp [w,z]
  have dom (s : unitInterval) : w s ∈ R.D :=
    R.domain y hy _ ⟨mul_nonneg R.length.le s.property.1,
      mul_le_of_le_one_right R.length.le s.property.2⟩
  obtain ⟨δ,dp,loc⟩ := uniform_germ (fun a b : unitInterval =>
    B.d (R.f (w a)) (R.f (w b)) = |(w b).re-(w a).re| ∧
    B.mid (R.f (w a)) (R.f (w b)) = R.f ((w a+w b)/2)) (by
      intro s
      obtain ⟨U,un,h⟩ := ch R.op R.nat _ (dom s) (inside s)
      exact ⟨w ⁻¹' U,cw.continuousAt un,fun a ha b hb => h _ ha _ hb (by simp [w,z,xy])⟩)
  have seam : ∀ᶠ t : ℝ in 𝓝 0, R.cylinder = true →
      B.mid (R.f (z (1-t))) (R.f (z t)) = R.f (w 0) := by
    by_cases cy : R.cylinder = true
    · obtain ⟨U,un,h⟩ := ch R.op R.nat _ (dom 0) (inside 0)
      have sh := horizontal_translation R.nat R.op R.length (R.domain _ hy) (R.seam cy _ hy)
      have z0 : z 0 = xy 0 y := wz
      rw [← z0] at sh
      have n : U ∈ 𝓝 (z 0) := un
      have mn : Tendsto (fun t => z (-t)) (𝓝 (0:ℝ)) (𝓝 (z 0)) := by
        simpa only [neg_zero] using (show Continuous (fun t : ℝ => z (-t)) by fun_prop).continuousAt (x := 0) |>.tendsto
      filter_upwards [mn.eventually sh, mn n, cz.continuousAt n] with t e a b _
      change R.f (z (-t)) = R.f (xy R.T y + (z (-t) - z 0)) at e
      rw [show z (1-t) = xy R.T y + (z (-t) - z 0) by simp [z,xy]; ring,← e,
        (h _ a _ b (by simp [z,xy])).2, show (z (-t)+z t)/2 = w 0 by simp [w,z,xy]; ring]
    · exact Eventually.of_forall fun _ h => (cy h).elim
  obtain ⟨ε,ep,sm⟩ := Metric.eventually_nhds_iff.mp seam
  refine ⟨min δ ε,lt_min dp ep,?_⟩
  intro N n small p
  have np : 0 < N := by omega
  have pn : (0:ℝ) < N := by positivity
  have single : 1/(N:ℝ) < min δ ε := (div_lt_div_of_pos_right one_lt_two pn).trans small
  have stepD (i : ℕ) (hi : i < N) : B.d (p i) (p (i+1)) = R.T / N := by
    have e := (loc _ _ (show dist (pt N i) (pt N (i+1)) < δ by
      rw [step hi]; exact (lt_min_iff.mp single).1)).1
    refine e.trans ?_
    simp only [w,z,xy,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,val np hi.le,val np hi]
    rw [show R.T * (↑(i+1:ℕ)/N) - R.T * ((i:ℝ)/N) = R.T/N by push_cast; ring,
      abs_of_pos (div_pos R.length pn)]
  refine ⟨?_,?_,?_⟩
  · unfold ShorteningData.len
    rw [Finset.sum_congr rfl (fun i hi => stepD i (Finset.mem_range.mp hi))]
    simp [nsmul_eq_mul,mul_div_cancel₀ _ pn.ne']
  · intro i hi
    have dd : dist (pt N i) (pt N (i+2)) < δ := by
      refine lt_of_le_of_lt (dist_triangle _ (pt N (i+1)) _) ?_
      rw [step (by omega : i < N),step (by omega : i+1 < N),← add_div,one_add_one_eq_two]
      exact (lt_min_iff.mp small).1
    refine (loc _ _ dd).2.trans (congrArg R.f ?_)
    simp [w,z,xy,val np (by omega : i ≤ N),val np hi,val np (by omega : i+1 ≤ N)]
    ring
  · intro cy
    have e := sm (y := 1/(N:ℝ)) (by
      rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      exact (lt_min_iff.mp single).2) cy
    unfold p
    rw [start np]
    change B.mid (R.f (z (pt N (N-1)).val)) (R.f (z (pt N 1).val)) = R.f (w 0)
    rw [val np (Nat.sub_le _ _),val np (by omega : 1 ≤ N),Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,sub_div,div_self pn.ne']
    exact e

end ReturnBox
end Teichmuller.Hubbard
