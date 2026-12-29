/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinReduction
public import Mathlib.Data.ZMod.Basic
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
namespace ModTwo
variable {S : Type} [TopologicalSpace S]
abbrev Edge (S : Type) := I → S
abbrev Tile (S : Type) [TopologicalSpace S] := C(I × I,S)
def boundary (c : Edge S → ZMod 2) (H : Tile S) : ZMod 2 :=
  c (fun t => H (0,t)) + c (fun t => H (1,t)) +
  (c (fun t => H (t,0)) + c (fun t => H (t,1)))
def loop (f : ℝ → S) : Edge S := fun t => f t.val
structure Cocycle (S : Type) [TopologicalSpace S] where
  eval : Edge S → ZMod 2
  point : ∀ x, eval (fun _ => x) = 0
  closed : ∀ H : Tile S, boundary eval H = 0

theorem twice (a : ZMod 2) : a + a = 0 := by revert a; decide
theorem cancel {a b : ZMod 2} (e : a + b = 0) : a = b :=
  add_right_cancel (e.trans (twice b).symm)

theorem reverse (c : Cocycle S) {g : ℝ → S} (hg : Simple g) :
    c.eval (fun t => g (-t.val)) = c.eval (loop g) := by
  let H : Tile S := ⟨fun p => g (p.1.val * (1-p.2.val)),hg.cont.comp (by fun_prop)⟩
  have a := c.closed H
  unfold boundary H at a
  simp only [ContinuousMap.coe_mk,(show (0:I).val = 0 from rfl),(show (1:I).val = 1 from rfl),
    zero_mul,one_mul,sub_zero,sub_self,mul_one,mul_zero,c.point,zero_add,add_zero] at a
  have e : (fun t : I => g (1-t.val)) = (fun t : I => g (-t.val)) := by
    funext t
    rw [sub_eq_add_neg,add_comm,hg.period]
  rw [e] at a
  exact cancel a

theorem invariant (c : Cocycle S) {f g : ℝ → S} (hg : Simple g) (free : Free ∅ f g) :
    c.eval (loop f) = c.eval (loop g) := by
  obtain ⟨s,hs,H,_,side,l,r⟩ := free
  have a := c.closed H
  unfold boundary at a
  rw [funext side,twice,add_zero,funext l,funext r] at a
  rcases hs with rfl|rfl
  · simp only [one_mul] at a
    exact cancel a
  · simp only [neg_one_mul] at a
    exact (cancel a).trans (reverse c hg)

/-- A finite cubical filling, specified by equality on arbitrary normalized
edge tests. Internal edges must cancel even for nonclosed tests. -/
def Fills (T : List (Tile S)) (u : Edge S) : Prop :=
  ∀ c : Edge S → ZMod 2, (∀ x, c (fun _ => x) = 0) →
    (T.map (boundary c)).sum = c u

theorem vanishes {T : List (Tile S)} {u : Edge S} (h : Fills T u) (c : Cocycle S) :
    c.eval u = 0 := by
  rw [← h c.eval c.point]
  clear h
  induction T with
  | nil => rfl
  | cons H T ih => simp only [List.map_cons,List.sum_cons,c.closed,ih,zero_add]

/-- At a cut the two exposed edges occur once each. The collar contributes
both once more and the two copies of the transverse segment cancel. -/
def rim (D : Cut S) (t : I) : Edge S :=
  fun s => D.b (Circle.exp (2 * Real.pi * s.val),t)
def band (D : Cut S) : Tile S :=
  ⟨fun p => D.b (Circle.exp (2 * Real.pi * p.2.val),p.1),D.b.continuous.comp (by fun_prop)⟩
theorem band_boundary (D : Cut S) (c : Edge S → ZMod 2) :
    boundary c (band D) = c (rim D 0) + c (rim D 1) := by
  have eq : (fun t : I => band D (t,0)) = (fun t : I => band D (t,1)) := by
    funext t
    simp [band,Circle.exp_two_pi]
  unfold boundary
  rw [eq,twice,add_zero]
  rfl

def Pants (D : Cut S) (T : List (Tile S)) (g : ℝ → S) : Prop :=
  ∀ c : Edge S → ZMod 2, (∀ x, c (fun _ => x) = 0) →
    (T.map (boundary c)).sum = c (loop g) + (c (rim D 0) + c (rim D 1))

theorem close_pants {D : Cut S} {T : List (Tile S)} {g : ℝ → S} (h : Pants D T g) :
    Fills (band D :: T) (loop g) := by
  intro c point
  rw [List.map_cons,List.sum_cons,band_boundary,h c point,add_left_comm,twice,add_zero]

theorem obstruction {D : Cut S} {T : List (Tile S)} {f g : ℝ → S}
    (hg : Simple g) (free : Free ∅ f g) (pants : Pants D T g)
    (c : Cocycle S) (dual : c.eval (loop f) = 1) : False := by
  exact one_ne_zero (dual.symm.trans ((invariant c hg free).trans (vanishes (close_pants pants) c)))
end ModTwo
end Surface.Epstein
end
open Surface.Epstein.ModTwo
#print axioms obstruction
