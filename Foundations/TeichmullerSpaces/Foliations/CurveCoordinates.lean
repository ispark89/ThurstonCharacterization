/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Foliations.TwistLimit

@[expose] public section
open Surface Surface.FiniteType
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Foliations

namespace MF
variable {S : Type} [TopologicalSpace S] {P : Set S}

/-- Essential unoriented curves. Repeated coordinates for isotopic representatives
are harmless. No enumeration of the curves is fixed. -/
abbrev Curve (P : Set S) := ↥{C | Essential P C}
abbrev Coordinates (P : Set S) := Curve P → ℝ

/-- Minimum finite intersection over ambient isotopies relative to P. -/
def geom (c d : Curve P) : ℝ :=
  ((sInf {k : ℕ | ∃ A B : Set S, CurveIsotopic P c.val A ∧ CurveIsotopic P d.val B ∧
    (A ∩ B).Finite ∧ (A ∩ B).ncard = k} : ℕ) : ℝ)

def ray (c : Curve P) (w : ℝ) : Coordinates P := fun d => w * geom c d

def simple (P : Set S) : Set (Coordinates P) :=
  {f | ∃ c : Curve P, ∃ w : ℝ, 0 < w ∧ f = ray c w}

/-- Thurston intersection-coordinate convention, including the zero foliation
even if there are no essential curves. This defines the model. It does not
identify a geometric quotient by Whitehead moves with this completion. -/
def space (P : Set S) : Set (Coordinates P) := closure (insert 0 (simple P))

def component {n : ℕ} (a : CurveSystem P n) (j : Fin n) : Curve P :=
  ⟨a.curve j, a.essential j⟩

/-- An alternative starting set for the completion, allowing several components. -/
def multi (P : Set S) : Set (Coordinates P) :=
  {f | ∃ n : ℕ, ∃ a : CurveSystem P n, ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧
    f = fun d => ∑ j, w j * geom (component a j) d}

theorem simple_subset_multi : simple P ⊆ multi P := by
  rintro _ ⟨c,w,p,rfl⟩
  let a : CurveSystem P 1 := ⟨one_pos,fun _ => c.val,fun _ => c.property,
    fun i j ne => (ne (Subsingleton.elim i j)).elim,
    fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  refine ⟨1,a,fun _ => w,fun _ => p.le,?_⟩
  ext d
  simp [component,a,ray]

/-- Geometric inputs to the independent multitwist argument. This is a predicate,
not an axiom. The twists only enter through their intersection estimates. -/
def TwistEstimate (P : Set S) : Prop :=
  ∀ {n : ℕ} (a : CurveSystem P n), ∃ b : Curve P,
    (∀ j, 0 < geom (component a j) b) ∧ ∃ tw : (Fin n → ℕ) → Curve P,
    ∀ e, (∀ j, 0 < e j) → ∀ d,
      |geom (tw e) d - ∑ j, (e j : ℝ) * geom (component a j) b * geom (component a j) d|
        ≤ geom b d

theorem multi_subset_closure_simple (twist : TwistEstimate P) :
    multi P ⊆ closure (simple P) := by
  rintro _ ⟨n,a,w,hw,rfl⟩
  obtain ⟨b,cross,tw,est⟩ := twist a
  obtain ⟨γ,r,pos,lim⟩ := multitwist_approx geom (component a) w hw b cross tw est
  exact mem_closure_of_tendsto lim (.of_forall fun m => ⟨γ m,r m,pos m,rfl⟩)

theorem closure_multi (twist : TwistEstimate P) :
    closure (multi P) = closure (simple P) :=
  le_antisymm (closure_minimal (multi_subset_closure_simple twist) isClosed_closure)
    (closure_mono simple_subset_multi)

theorem completion_eq (twist : TwistEstimate P) :
    closure (insert 0 (multi P)) = space P := by
  simp only [space, insert_eq, closure_union, closure_multi twist]

theorem simple_dense_away_zero {f : Coordinates P} (hf : f ∈ space P) (ne : f ≠ 0) :
    f ∈ closure (simple P) := by
  simp only [space, insert_eq, closure_union, closure_singleton] at hf
  exact hf.resolve_left ne

end MF
end Teichmuller.Foliations
end
