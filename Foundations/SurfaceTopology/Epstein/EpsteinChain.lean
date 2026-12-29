/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinParity
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
namespace ModTwo
variable {S : Type} [TopologicalSpace S]

/-- Two slits to the boundary convert the peripheral loops into loops
based at the common endpoint of the slits. The third square fills their
product against the outer boundary. No orientation convention is needed
for the order of the three faces. Edge parametrizations are explicit. -/
structure SlitSquares (D : Cut S) (g : ℝ → S) where
  left : Tile S
  right : Tile S
  center : Tile S
  rimL : ∀ t, left (0,t) = rim D 0 t
  rimR : ∀ t, right (0,t) = rim D 1 t
  slitL : ∀ t, left (t,0) = left (t,1)
  slitR : ∀ t, right (t,0) = right (t,1)
  seamL : ∀ t, center (0,t) = left (1,t)
  seamR : ∀ t, center (1,t) = right (1,t)
  outer : ∀ t, center (t,0) = loop g t
  vertex : ∀ t, center (t,1) = center (0,1)

namespace SlitSquares
variable {D : Cut S} {g : ℝ → S} (P : SlitSquares D g)

def chain := [P.left,P.right,P.center]
theorem fundamental : Pants D P.chain g := by
  intro c point
  simp only [chain,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,boundary,
    funext P.rimL,funext P.rimR,funext P.slitL,funext P.slitR,funext P.seamL,
    funext P.seamR,funext P.outer,funext P.vertex,point,twice,add_zero]
  have cancel4 (a b x y z : ZMod 2) :
      a + x + (b + y + (x + y + z)) = z + (a+b) := by
    calc
      _ = z + (a+b) + (x+x) + (y+y) := by ac_rfl
      _ = _ := by rw [twice,twice,add_zero,add_zero]
  exact cancel4 _ _ _ _ _

theorem filled : Fills (band D :: P.chain) (loop g) := close_pants P.fundamental
end SlitSquares
end ModTwo
end Surface.Epstein
end
#print axioms Surface.Epstein.ModTwo.SlitSquares.filled
