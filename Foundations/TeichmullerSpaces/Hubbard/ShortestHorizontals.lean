/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.CompactMid
public import Foundations.TeichmullerSpaces.Hubbard.RegularMid

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

variable [CompactSpace X] [ConnectedSpace X]

/-- Build one uniform midpoint rule over the image of a compact homotopy.
The excisions avoid this image, so corners never affect its measured length. -/
theorem shortening_atlas (nz : ∃ x, x ∉ q.zeroLocus) (kp : 0 < K) :
    ShorteningAtlas q K := by
  intro A kc dis
  obtain ⟨Y,F,yc,ay,yp,ff,bdy⟩ := square_excision nz kc dis
  have patch (x : ↥Y) : ∃ (d : ↥Y → ↥Y → ℝ) (m : ↥Y → ↥Y → ↥Y) (U : Set ↥Y),
      U ∈ 𝓝 x ∧ LocalMid d m U ∧
      ∀ y ∈ U, (y ≠ x ∨ x.val ∉ F ∩ frontier Y) → MidRule q K d m y := by
    by_cases ix : x.val ∈ interior Y
    · by_cases sg : x.val ∈ singularSet q
      · obtain ⟨d,m,U,un,lm,rule⟩ := singular_mid nz kp x ix (disjoint_left.mp yp x.property) sg
        exact ⟨d,m,U,un,lm,fun y hy _ => rule y hy⟩
      obtain ⟨d,m,U,un,lm,rule⟩ := regular_mid (F := ∅) kp x sg (Or.inl ix)
      exact ⟨d,m,U,un,lm,fun y hy _ => rule y hy (Or.inr (notMem_empty _))⟩
    have edge : x.val ∈ frontier Y := ⟨subset_closure x.property,ix⟩
    have reg : x.val ∉ singularSet q := by
      obtain ⟨D,f,_,_,_,nf,h0,e,_⟩ := bdy x.val edge
      rw [← e]
      exact nf.avoids_singularSet h0
    obtain ⟨d,m,U,un,lm,rule⟩ := regular_mid kp x reg (Or.inr (bdy x.val edge))
    exact ⟨d,m,U,un,lm,fun y hy h => rule y hy (h.imp_right fun n i => n ⟨i,edge⟩)⟩
  obtain ⟨B,loc,rules⟩ := compact_mid nz kp yc ff patch
  exact interior_mid kp ay B loc rules

/-- Shortest horizontal segments and circumferences on a finite-type
surface. The homotopy can pass through unmarked zeros. -/
theorem minimizing_rows (nz : ∃ x, x ∉ q.zeroLocus) (kp : 0 < K) :
    MinimizingRows q (canonicalModel nz kp).restrict :=
  (shortening_atlas nz kp).minimizing nz kp

end Teichmuller.Hubbard
