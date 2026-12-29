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
variable {S : Type} [TopologicalSpace S] (u : C(S,Circle))
def angle (x : S) := (u x : ℂ).arg
def jump (p : Edge S) (n : ℤ) : Prop :=
  ∃ v : C(I,ℝ), (∀ t, Circle.exp (v t) = u (p t)) ∧
    v 0 = angle u (p 0) ∧ v 1 = angle u (p 1) + n * (2*Real.pi)
open Classical in
def index (p : Edge S) := if h : ∃ n, jump u p n then h.choose else (0:ℤ)

theorem index_eq {p : Edge S} (v : C(I,ℝ)) (hv : ∀ t, Circle.exp (v t) = u (p t))
    (n : ℤ) (hn : v 1 - v 0 = angle u (p 1) - angle u (p 0) + n * (2*Real.pi)) :
    index u p = n := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp ((hv 0).trans (Circle.exp_arg _).symm)
  change v 0 = angle u (p 0) + k * (2*Real.pi) at hk
  have ex : jump u p n := by
    refine ⟨⟨fun t => v t - k * (2*Real.pi),by fun_prop⟩,fun t => ?_,?_,?_⟩
    · rw [← hv]
      apply Circle.exp_eq_exp.mpr
      exact ⟨-k,by simp [sub_eq_add_neg]⟩
    · change v 0 - _ = _; linarith
    · change v 1 - _ = _; linarith
  have h : ∃ m, jump u p m := ⟨n,ex⟩
  unfold index
  rw [dite_eq_left h]
  obtain ⟨w,hw,a,b⟩ := h.choose_spec
  obtain ⟨z,hz,c,d⟩ := ex
  have eq := Circle.isCoveringMap_exp.eq_of_comp_eq w.continuous z.continuous
    (funext fun t => (hw t).trans (hz t).symm) 0 (a.trans c.symm)
  have e := b.symm.trans ((congrFun eq 1).trans d)
  exact_mod_cast (mul_left_inj' Real.two_pi_pos.ne').mp (add_left_cancel e)

theorem increment {p : Edge S} (v : C(I,ℝ)) (hv : ∀ t, Circle.exp (v t) = u (p t)) :
    v 1 - v 0 = angle u (p 1) - angle u (p 0) + index u p * (2*Real.pi) := by
  have h (t : I) : ∃ k : ℤ, v t = angle u (p t) + k * (2*Real.pi) :=
    Circle.exp_eq_exp.mp ((hv t).trans (Circle.exp_arg _).symm)
  obtain ⟨m,a⟩ := h 0
  obtain ⟨n,b⟩ := h 1
  have e : v 1 - v 0 = angle u (p 1) - angle u (p 0) + ((n-m:ℤ):ℝ) * (2*Real.pi) := by
    rw [a,b,Int.cast_sub]; ring
  rw [index_eq u v hv _ e]; exact e

theorem square (H : Tile S) :
    index u (fun t => H (0,t)) - index u (fun t => H (1,t)) =
    index u (fun t => H (t,0)) - index u (fun t => H (t,1)) := by
  let F := u.comp H
  let a : C(I,Circle) := ⟨fun t => F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨w,hw,_⟩ := Circle.isCoveringMap_exp.exists_path_lifts a _ (Circle.exp_arg _).symm
  have base (t : I) : F (0,t) = Circle.exp (w t) := (congrFun hw t).symm
  let v := Circle.isCoveringMap_exp.liftHomotopy F w base
  have hv := Circle.isCoveringMap_exp.liftHomotopy_lifts F w base
  have h (p : I → I × I) (cp : Continuous p) :=
    increment u (p:=fun t => H (p t)) ⟨v ∘ p,v.continuous.comp cp⟩ (fun t => congrFun hv (p t))
  have a := h (fun t => (0,t)) (by fun_prop)
  have b := h (fun t => (1,t)) (by fun_prop)
  have c := h (fun t => (t,0)) (by fun_prop)
  have d := h (fun t => (t,1)) (by fun_prop)
  simp only [ContinuousMap.coe_mk,comp_apply] at a b c d
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_sub,Int.cast_sub]
  apply (mul_left_inj' Real.two_pi_pos.ne').mp
  linarith

def pullback : Cocycle S where
  eval p := (index u p : ZMod 2)
  point x := by
    rw [index_eq u (p:=fun _ => x) ⟨fun _ => angle u x,continuous_const⟩
      (fun _ => Circle.exp_arg _) 0 (by simp),Int.cast_zero]
  closed H := by
    have e := congrArg (fun n : ℤ => (n : ZMod 2)) (square u H)
    have sub (x y : ZMod 2) : x-y = x+y := by revert x y; decide
    simp only [Int.cast_sub,sub] at e
    unfold boundary
    rw [e,twice]

theorem detects {f : ℝ → S} (hf : Simple f)
    (h : ∀ t : I, u (f t.val) = Circle.exp (2*Real.pi*t.val)) :
    (pullback u).eval (loop f) = 1 := by
  change (index u (loop f) : ZMod 2) = _
  have e : loop f 1 = loop f 0 := by simpa [loop] using hf.period 0
  rw [index_eq u (p:=loop f) ⟨fun t => 2*Real.pi*t.val,by fun_prop⟩
    (fun t => (h t).symm) 1 (by rw [e]; simp),Int.cast_one]
end ModTwo
end Surface.Epstein
end
#print axioms Surface.Epstein.ModTwo.detects
