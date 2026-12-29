/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MetricUniqueness

@[expose] public section
noncomputable section
namespace Teichmuller.Hubbard

/-- Metric inequalities needed for simultaneous midpoint replacement.
Only configurations of bounded size enter the shortening process. -/
structure ShorteningData (Y : Type) where
  d : Y → Y → ℝ
  mid : Y → Y → Y
  ρ : ℝ
  pos : 0 < ρ
  nonneg : ∀ a b, 0 ≤ d a b
  refl : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a b ≤ 4*ρ → d b c ≤ 4*ρ → d a c ≤ d a b + d b c
  avg : ∀ a b c e, d a b ≤ 4*ρ → d a c ≤ 4*ρ → d a e ≤ 4*ρ →
    d b c ≤ 4*ρ → d b e ≤ 4*ρ → d c e ≤ 4*ρ →
    d (mid a b) (mid c e) ≤ (d a c + d b e)/2
  same : ∀ a, mid a a = a

namespace ShorteningData

variable {Y : Type} (B : ShorteningData Y)

def valid (N : ℕ) (p : ℕ → Y) := ∀ i < N, B.d (p i) (p (i+1)) ≤ B.ρ

def close (N : ℕ) (p q : ℕ → Y) :=
  B.valid N p ∧ B.valid N q ∧ p 0 = q 0 ∧ p N = q N ∧ ∀ i ≤ N, B.d (p i) (q i) ≤ B.ρ

def straight (N : ℕ) (p : ℕ → Y) := ∀ i, i+2 ≤ N → B.mid (p i) (p (i+2)) = p (i+1)

def len (N : ℕ) (p : ℕ → Y) := ∑ i ∈ Finset.range N, B.d (p i) (p (i+1))

end ShorteningData
end Teichmuller.Hubbard
