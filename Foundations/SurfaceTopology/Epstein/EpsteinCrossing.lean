/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDual
public import Foundations.SurfaceTopology.Epstein.EpsteinJoin
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open ModTwo
namespace Cut
variable [ChartedSpace Plane S] (T : Cut S)

/-- A traversal of the transverse band followed by a return outside it. -/
def Once (f : ℝ → S) : Prop :=
  (∀ s : I, ∃ z, f (half s).val = T.b (z,s)) ∧
  ∀ s : I, f (high s).val ∈ T.extSet

theorem dual {f : ℝ → S} (hf : Simple f) (pass : T.Once f) :
    ∃ c : Cocycle S, c.eval (loop f) = 1 ∧
      ∀ g : ℝ → S, range g ⊆ T.extSet → c.eval (loop g) = 0 := by
  let w : C(I,Circle) := ⟨fun s => Circle.exp (2*Real.pi*s.val),by fun_prop⟩
  obtain ⟨u,ext,bandEq⟩ := T.glue (ContinuousMap.const _ (1:Circle)) w
    (fun _ => by simp [w]) (fun _ => by simp [w,Circle.exp_two_pi])
  let v : C(I,ℝ) := ⟨fun s => 2*Real.pi*min (2*s.val) 1,by fun_prop⟩
  have pr (t : I) : Circle.exp (v t) = u (loop f t) := by
    rcases le_total t.val (1/2) with a|a
    · let s : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
      have eq : t = half s := Subtype.ext (show t.val = 2*t.val/2 by ring)
      obtain ⟨z,hz⟩ := pass.1 s
      have b : loop f t = T.b (z,s) := (congrArg (loop f) eq).trans hz
      rw [b,bandEq]
      change Circle.exp (2*Real.pi*min (2*t.val) 1) = _
      rw [min_eq_left (by linarith : 2*t.val ≤ 1)]
      rfl
    · let s : I := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
      have eq : t = high s := Subtype.ext (show t.val = (1+(2*t.val-1))/2 by ring)
      have h : loop f t ∈ T.extSet := by rw [eq]; exact pass.2 s
      have b : u (loop f t) = 1 := ext ⟨_,h⟩
      change Circle.exp (2*Real.pi*min (2*t.val) 1) = _
      rw [b,min_eq_right (by linarith : 1 ≤ 2*t.val),mul_one,Circle.exp_two_pi]
  refine ⟨pullback u,?_,?_⟩
  · have e : loop f 1 = loop f 0 := by simpa [loop] using hf.period 0
    change (index u (loop f) : ZMod 2) = _
    rw [index_eq u v pr 1 (by rw [e]; norm_num [v]),Int.cast_one]
  · intro g off
    have a (t : I) : u (loop g t) = 1 := ext ⟨_,off (mem_range_self t.val)⟩
    change (index u (loop g) : ZMod 2) = _
    rw [index_eq u (p:=loop g) (ContinuousMap.const _ 0)
      (fun t => by simp [a]) 0 (by simp [angle,a]),Int.cast_zero]

theorem excludes {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (pass : T.Once f)
    (off : range g ⊆ T.extSet) (free : Free ∅ f g) : False := by
  obtain ⟨c,a,b⟩ := T.dual hf pass
  exact one_ne_zero (a.symm.trans ((invariant c hg free).trans (b g off)))
end Cut
end Surface.Epstein
end
#print axioms Surface.Epstein.Cut.excludes
