/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ShorteningData
public import Foundations.TeichmullerSpaces.Hubbard.TrackedUniqueness

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

/-- The auxiliary distance agrees with the horizontal speed and may be
smaller than the Euclidean flat metric in other directions. -/
def ShorteningAtlas (q : QuadraticDifferential P) (K : ℝ) : Prop :=
  ∀ A : Set X, IsCompact A → Disjoint A P → ∃ B : ShorteningData X,
    (∀ x ∈ A, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, B.d a b ≤ flatDist q K a b) ∧
    (∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
      ∀ z ∈ D, f z ∈ A → ∃ U ∈ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U, u.im = v.im →
      B.d (f u) (f v) = |v.re-u.re| ∧ B.mid (f u) (f v) = f ((u+v)/2))

theorem uniform_germ {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (R : Y → Y → Prop) (germ : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, R y z) :
    ∃ δ > 0, ∀ a b, dist a b < δ → R a b := by
  choose U u r using germ
  obtain ⟨δ,dp,sub⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Y))
    (fun x => isOpen_interior (s := U x)) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (u x)⟩)
  refine ⟨δ,dp,fun a b h => ?_⟩
  obtain ⟨x,hx⟩ := sub b trivial
  exact r x a (interior_subset (hx h)) b (interior_subset (hx (Metric.mem_ball_self dp)))

namespace Grid

def pt (N i : ℕ) : unitInterval := projIcc (0:ℝ) 1 zero_le_one ((i:ℝ)/N)

variable {N i : ℕ}
theorem val (n : 0 < N) (h : i ≤ N) : (pt N i).val = (i:ℝ)/N := by
  have mem : (i:ℝ)/N ∈ Icc (0:ℝ) 1 := ⟨by positivity,
    (div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast h)⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one mem)

theorem start (n : 0 < N) : pt N 0 = 0 := Subtype.ext (by simp [val n (Nat.zero_le N)])
theorem last (n : 0 < N) : pt N N = 1 :=
  Subtype.ext (by simp [val n le_rfl, (by positivity : (N:ℝ) ≠ 0)])

theorem mono (N : ℕ) : Monotone (pt N) :=
  fun _ _ h => monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

theorem step (h : i < N) : dist (pt N i) (pt N (i+1)) = 1/(N:ℝ) := by
  have n := Nat.zero_lt_of_lt h
  change dist (pt N i).val (pt N (i+1)).val = _
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (pt N i).val ≤ (pt N (i+1)).val from mono N i.le_succ)),
    val n h.le,val n h]
  push_cast
  ring

theorem fine {δ : ℝ} (dp : 0 < δ) : ∃ N : ℕ, 2 ≤ N ∧ 2/(N:ℝ) < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/δ)
  refine ⟨n+2,by omega,?_⟩
  rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ dp]
  push_cast; linarith

end Grid
end Teichmuller.Hubbard
