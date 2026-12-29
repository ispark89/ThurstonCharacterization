/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinLocal
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
variable {S : Type} [TopologicalSpace S]
def turn (a b : ℝ) (t : I) := (1-t.val)*a+t.val*b
def arcValue (c : Cocycle S) (u : C(ℝ,S)) (a b : ℝ) := c.eval (u ∘ turn a b)
theorem arcValue_add (c : Cocycle S) (u : C(ℝ,S)) (a b d : ℝ) :
    arcValue c u a d = arcValue c u a b + arcValue c u b d := by
  let H : Tile S := ⟨fun z => u (turn (turn a b z.1) d z.2),u.continuous.comp (by unfold turn; fun_prop)⟩
  have e := c.closed H
  have l : (fun t => H (0,t)) = u ∘ turn a d := by funext; simp [H,turn]
  have r : (fun t => H (1,t)) = u ∘ turn b d := by funext; simp [H,turn]
  have j : (fun t => H (t,0)) = u ∘ turn a b := by funext; simp [H,turn]
  have k : (fun t => H (t,1)) = fun _ => u d := by funext; simp [H,turn]
  unfold boundary at e
  rw [l,r,j,k,c.point,add_zero,add_assoc,add_comm (c.eval (u ∘ turn b d))] at e
  exact cancel e

theorem arcValue_period (c : Cocycle S) (u : C(ℝ,S)) (T : ℝ) (per : Periodic u T)
    (a : ℝ) (n : ℤ) : arcValue c u a (a+n*T) = n * arcValue c u 0 T := by
  have step (b : ℝ) : arcValue c u b (b+T) = arcValue c u 0 T := by
    have eq : arcValue c u T (b+T) = arcValue c u 0 b := by
      apply congrArg c.eval
      funext t
      change u (turn _ _ _) = u _
      rw [show turn T (b+T) t = turn 0 b t + T by unfold turn; ring,per]
    have e := (arcValue_add c u 0 b (b+T)).symm.trans (arcValue_add c u 0 T (b+T))
    rw [eq,add_comm (arcValue c u 0 T)] at e
    exact add_left_cancel e
  induction n using Int.induction_on with
  | zero =>
    rw [Int.cast_zero,Int.cast_zero,zero_mul,zero_mul,add_zero]
    unfold arcValue
    rw [show u ∘ turn a a = (fun _ => u a) by funext t; change u (turn a a t) = u a; congr 1; unfold turn; ring,c.point]
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,
      arcValue_add c u a (a+((n:ℤ):ℝ)*T),step,ih,Int.cast_add,Int.cast_one,add_mul,one_mul]
  | pred n ih =>
    have h := arcValue_add c u a (a+((-(n:ℤ)-1:ℤ):ℝ)*T) (a+((-(n:ℤ):ℤ):ℝ)*T)
    rw [ih] at h
    have eq : a+((-(n:ℤ):ℤ):ℝ)*T = a+((-(n:ℤ)-1:ℤ):ℝ)*T + T := by push_cast; ring
    rw [eq,step] at h
    apply add_right_cancel (b:=arcValue c u 0 T)
    rw [← h,Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_add_cancel]

theorem lift_eval (c : Cocycle S) (u : C(ℝ,S)) (v : C(I,ℝ)) :
    c.eval (u ∘ v) = arcValue c u (v 0) (v 1) := by
  let H : Tile S := ⟨fun z => u (turn (v z.2) (turn (v 0) (v 1) z.2) z.1),
    u.continuous.comp (by unfold turn; fun_prop)⟩
  have e := c.closed H
  have l : (fun t => H (0,t)) = u ∘ v := by funext; simp [H,turn]
  have r : (fun t => H (1,t)) = u ∘ turn (v 0) (v 1) := by funext; simp [H,turn]
  have j : (fun t => H (t,0)) = fun _ => u (v 0) := by funext; simp [H,turn]; congr 1; ring
  have k : (fun t => H (t,1)) = fun _ => u (v 1) := by funext; simp [H,turn]; congr 1; ring
  unfold boundary at e
  rw [l,r,j,k,c.point,c.point,zero_add,add_zero] at e
  exact cancel e
end Surface.Epstein.ModTwo
namespace Surface.Epstein.Cut
open Surface.Curves
open ModTwo
variable {S : Type} [TopologicalSpace S] [T2Space S] (D : Cut S)

theorem rim_degree (r : I) (a : C(I,S)) (cl : a 0 = a 1) (sub : ∀ t, a t ∈ D.level r) :
    ∃ n : ℤ, ∀ c : Cocycle S, c.eval a = n * c.eval (rim D r) := by
  let j (z : Circle) := D.b (z,r)
  have cj : Continuous j := D.b.continuous.comp (continuous_id.prodMk continuous_const)
  have ij : Injective j := fun _ _ h => congrArg Prod.fst (D.inj h)
  let E := (cj.isClosedEmbedding ij).isEmbedding.toHomeomorph
  let w : C(I,Circle) := ⟨fun t => E.symm ⟨a t,sub t⟩,E.symm.continuous.comp (a.continuous.subtype_mk _)⟩
  have eq (t) : j (w t) = a t := congrArg Subtype.val (E.apply_symm_apply ⟨a t,sub t⟩)
  obtain ⟨v,hv,_⟩ := Circle.isCoveringMap_exp.exists_path_lifts w _ (Circle.exp_arg _).symm
  have p (t) : j (Circle.exp (v t)) = a t := (congrArg j (congrFun hv t)).trans (eq t)
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (ij ((p 1).trans (cl.symm.trans (p 0).symm)))
  let u : C(ℝ,S) := ⟨j ∘ Circle.exp,cj.comp Circle.exp.continuous⟩
  have per : Periodic u (2*Real.pi) := by
    intro t
    exact congrArg j (Circle.exp_eq_exp.mpr ⟨1,by simp⟩)
  refine ⟨n,fun c => ?_⟩
  have base : u ∘ turn 0 (2*Real.pi) = rim D r := by
    funext t
    change j (Circle.exp _) = j (Circle.exp _)
    rw [show turn 0 (2*Real.pi) t = 2*Real.pi*t.val by unfold turn; ring]
  rw [show ⇑a = u ∘ v from (funext p).symm,lift_eval,hn,arcValue_period c u _ per]
  unfold arcValue
  rw [base]

variable [ChartedSpace Plane S]
theorem DoubleCap.degree_formula {g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) (hg : Simple g) :
    ∃ m n : ℤ, ∀ c : Cocycle S, c.eval (loop g) = ((m:ZMod 2)+n)*c.eval (rim D 0) := by
  obtain ⟨s,i,⟨T⟩⟩ := h.rim_squares D hg
  obtain ⟨m,a⟩ := D.rim_degree _ ⟨fun t => T.A (0,t),
    T.A.continuous.comp (continuous_const.prodMk continuous_id)⟩ (T.al 0) T.a0
  obtain ⟨n,b⟩ := D.rim_degree _ ⟨fun t => T.B (0,t),
    T.B.continuous.comp (continuous_const.prodMk continuous_id)⟩ (T.bl 0) T.b0
  refine ⟨m,n,fun c => ?_⟩
  have e : c.eval (rim D 0) = c.eval (rim D 1) := cancel ((band_boundary D c.eval).symm.trans (c.closed _))
  rw [← shift_eval c hg s,T.evaluate c,add_mul]
  have u := a c
  have v := b c
  cases i <;> simp only [Bool.false_eq_true,↓reduceIte,ContinuousMap.coe_mk,← e] at u v <;>
    exact congrArg₂ (· + ·) u v
end Surface.Epstein.Cut
end
#print axioms Surface.Epstein.Cut.DoubleCap.degree_formula
