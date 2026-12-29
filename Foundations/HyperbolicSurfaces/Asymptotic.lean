/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.SliceEstimate

@[expose] public section
/-! # Douady–Hubbard Theorem 7.1 from the count and the cut collar -/
open Set
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open Collar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
  [hX : T2Space X] [hY : T2Space Y]
  [mX : IsManifold 𝓘(ℂ) ω X] [mY : IsManifold 𝓘(ℂ) ω Y]
  {P : Finset X} {C : Cover X} {D : Cover Y}

/-- DH Theorem 7.1(a–c) for any proven counting bound. The positive cutoff is strictly below log(√2+1).
The conclusion includes existence of a complete finite enumeration. -/
theorem theorem_7_1_of_count (j : Filling Y P) (hp : 0 < P.card)
    (g : ClosedGeodesic C) (hg : g.Simple) (D : Cover Y)
    {L : ℝ} (hL : 0 < L) (hshort : L < shortLimit)
    (cap : ∀ u : Finset (ClosedGeodesic D), Parallel j g u → u.card ≤ P.card + 1) :
    ∃ (s : ℕ) (a : Fin s → ClosedGeodesic D),
      ShortList j g L a ∧
      s ≤ P.card + 1 ∧
      (∀ i, g.length < (a i).length) ∧
      1 / g.length - 2 / Real.pi - ((P.card : ℝ) + 1) / L <
        (∑ i, 1 / (a i).length) ∧
      (∑ i, 1 / (a i).length) <
        1 / g.length + 2 * ((P.card : ℝ) + 1) / Real.pi := by
  obtain ⟨U, collars, _⟩ := HyperbolicSurface.theorem_6_3 (fun _ : Fin 1 => g) (fun _ => hg)
    (fun i k ne => (ne (Subsingleton.elim i k)).elim)
  obtain ⟨n,m,f,hn,sum,disj,ok⟩ := cut_sections j g (U 0) (collars 0)
  have empty : Selection j g L (∅ : Finset (ClosedGeodesic D)) :=
    ⟨by simp, by simp, by simp⟩
  obtain ⟨s,a,list,count,_⟩ := empty.extend hshort cap
  refine ⟨s,a,list,count,fun i => filling_strict j hp g (a i) (list.same i),
    ?_,list.upper hshort count⟩
  have pack := Cuts.grouped hL hshort list (fun i => f i '' Strip (m i)) m hn disj
    (fun i => Cuts.straighten D (ok i))
  have bound : 1 / g.length - 2 / Real.pi <
      ((P.card : ℝ) + 1) / L + ∑ i, 1 / (a i).length := by
    apply (mul_lt_mul_iff_right₀ (show 0 < Real.pi / 2 by positivity)).mp
    rw [mul_sub,← modulus_scale,show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp]
    exact (proposition_6_1_c g.pos).1.trans_le (sum ▸ pack)
  linarith

end Surface
end
