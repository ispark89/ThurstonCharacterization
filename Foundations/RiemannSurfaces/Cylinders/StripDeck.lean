/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.AnnulusLift
@[expose] public section
open Thurston Set Function Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Surface.FiniteType
/-- The intertwining identity extends to all deck transformations. -/
theorem all_translations {L : ℝ} {φ : ℂ → ℂ}
    (step : ∀ z ∈ strip L, φ (z + 1) = φ z + 1) (z : ℂ) (hz : z ∈ strip L) (n : ℤ) :
    φ (z + n) = φ z + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,step _ (by simpa [strip] using hz),ih,add_assoc]
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,← add_sub_assoc,← add_sub_assoc]
    have eq := step (z + (↑(-↑n : ℤ) : ℂ) - 1) (by simpa [strip] using hz)
    rw [sub_add_cancel,ih] at eq
    exact eq_sub_of_add_eq eq.symm

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X']

omit [ChartedSpace ℂ X] in
/-- Conjugacy of unit translations gives the same deck relation in
both directions, including exclusion of a shorter period. -/
theorem deck_relation {H L : ℝ} {u : ℂ → X} {φ : ℂ → ℂ}
    (emb : ∀ z ∈ strip H, ∀ w ∈ strip H, u z = u w ↔ ∃ n : ℤ, z = w + n)
    (k : X ≃ₜ X') (b : BijOn φ (strip L) (strip H))
    (step : ∀ z ∈ strip L, φ (z + 1) = φ z + 1)
    (z : ℂ) (hz : z ∈ strip L) (w : ℂ) (hw : w ∈ strip L) :
    k (u (φ z)) = k (u (φ w)) ↔ ∃ n : ℤ, z = w + (n : ℂ) * ((1:ℝ):ℂ) := by
  rw [k.injective.eq_iff,emb _ (b.mapsTo hz) _ (b.mapsTo hw)]
  exact exists_congr fun n => by
    rw [Complex.ofReal_one,mul_one,← all_translations step _ hw n]
    exact b.injOn.eq_iff hz (by simpa [strip] using hw)

end Surface.FiniteType
open Surface
namespace Quasiconformal.Tensor
theorem deck_local {X : Type} {H : ℝ} {u : ℂ → X}
    (emb : ∀ z ∈ strip H, ∀ w ∈ strip H, u z = u w ↔ ∃ n : ℤ, z = w + n)
    {x : ℂ} (hx : x ∈ strip H) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ strip H ∧ InjOn u W := by
  have op : IsOpen (strip H) := isOpen_lt Complex.continuous_im.abs continuous_const
  let W := strip H ∩ {z : ℂ | |z.re - x.re| < 1/2}
  refine ⟨W,op.inter (isOpen_lt (Complex.continuous_re.sub continuous_const).abs
    continuous_const),⟨hx,by simp⟩,inter_subset_left,?_⟩
  intro z hz w hw e
  obtain ⟨n,h⟩ := (emb z hz.1 w hw.1).mp e
  have he := congrArg Complex.re h
  simp only [Complex.add_re,Complex.intCast_re] at he
  obtain ⟨a,b⟩ := abs_lt.mp (show |z.re - x.re| < 1/2 from hz.2)
  obtain ⟨c,d⟩ := abs_lt.mp (show |w.re - x.re| < 1/2 from hw.2)
  have lo : (-1:ℝ) < n := by linarith
  have hi : (n:ℝ) < 1 := by linarith
  norm_cast at lo hi
  have hn : n = 0 := by omega
  simpa [hn] using h

end Quasiconformal.Tensor
end
