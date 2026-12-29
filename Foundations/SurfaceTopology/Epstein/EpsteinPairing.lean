/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinCases
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open ModTwo
namespace ModTwo
omit [T2Space S] in
theorem split_loop (c : Cocycle S) {x y z : S} (a : Path x y) (b : Path y z) :
    c.eval (a.trans b) = c.eval a + c.eval b := by
  let L := a.trans b
  let H : Tile S := ⟨fun t => L (Cut.high t.1 * t.2),L.continuous.comp (by unfold Cut.high; fun_prop)⟩
  have left : (fun t => H (0,t)) = a := by
    funext t
    change L (Cut.high 0 * t) = _
    have e : Cut.high 0 * t = Cut.half t := Subtype.ext
      (show (1+(0:ℝ))/2*t.val = t.val/2 by ring)
    rw [e]
    unfold L
    rw [Path.trans_apply,dite_eq_left (show (Cut.half t).val ≤ 1/2 from
      div_le_div_of_nonneg_right t.property.2 (by norm_num))]
    exact congrArg a (Subtype.ext (show 2*(t.val/2) = t.val by ring))
  have right : (fun t => H (1,t)) = L := by
    funext t
    change L (Cut.high 1 * t) = _
    rw [show Cut.high 1 = 1 by apply Subtype.ext; norm_num [Cut.high],one_mul]
  have top : (fun t => H (t,1)) = b := by
    funext t
    change L (Cut.high t * 1) = _
    rw [mul_one]
    have h := Path.extend_trans_of_half_le a b (t:=(Cut.high t).val)
      (show 1/2 ≤ (1+t.val)/2 by linarith [t.property.1])
    rw [Path.extend_apply,show 2*(Cut.high t).val-1 = t.val by unfold Cut.high; simp; ring,
      Path.extend_apply] at h
    exact h
  have bottom : (fun t => H (t,0)) = fun _ => L 0 := by
    funext t; change L (Cut.high t * 0) = _; rw [mul_zero]
  have e := c.closed H
  unfold boundary at e
  rw [left,right,bottom,top,c.point,zero_add,add_comm (c.eval a),add_assoc] at e
  exact cancel e

omit [T2Space S] in
theorem zero_on_slit (u : C(S,Circle)) {x y : S} (b : Path x y)
    (start : u x = 1) (last : u y = 1)
    (miss : ∀ t, u (b t) ≠ Circle.exp Real.pi) : (pullback u).eval b = 0 := by
  let q : C(I,Circle) := ⟨fun t => u (b t),u.continuous.comp b.continuous⟩
  have l : q 0 = Circle.exp 0 := by change u (b 0) = _; rw [b.source,start,Circle.exp_zero]
  have r : q 1 = Circle.exp 0 := by change u (b 1) = _; rw [b.target,last,Circle.exp_zero]
  obtain ⟨v,hv,h0⟩ := Circle.isCoveringMap_exp.exists_path_lifts q 0 l
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp ((congrFun hv 1).trans r)
  have pos := Real.pi_pos
  have e : v 1 = 0 := by
    rcases lt_trichotomy n 0 with a|a|a
    · have n1 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 v.continuous
        (show -Real.pi ∈ Icc (v 1) (v 0) by constructor <;> nlinarith)
      apply (miss t _).elim
      exact (congrFun hv t).symm.trans (Circle.exp_eq_exp.mpr ⟨-1,by rw [ht]; push_cast; ring⟩)
    · simpa [a] using hn
    · have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 v.continuous
        (show Real.pi ∈ Icc (v 0) (v 1) by constructor <;> nlinarith)
      exact (miss t ((congrFun hv t).symm.trans (congrArg Circle.exp ht))).elim
  change (index u b : ZMod 2) = _
  rw [index_eq u (p:=b) v (fun t => congrFun hv t) 0
    (by rw [e,h0,b.source,b.target]; simp [angle,start,last]),Int.cast_zero]
end ModTwo
namespace Cut
variable [ChartedSpace Plane S] (D : Cut S)
theorem core_dual :
    ∃ c : Cocycle S,
      (∀ (x y : S) (b : Path x y), x ∈ D.extSet → y ∈ D.extSet →
        (∀ t, b t ∉ D.level mid) → c.eval b = 0) ∧
      (∀ z : Circle, c.eval (fun t => D.b (z,t)) = 1) := by
  let w : C(I,Circle) := ⟨fun s => Circle.exp (2*Real.pi*s.val),by fun_prop⟩
  obtain ⟨u,ext,bandEq⟩ := D.glue (ContinuousMap.const _ (1:Circle)) w
    (fun _ => by simp [w]) (fun _ => by simp [w,Circle.exp_two_pi])
  have ex (x) (h : x ∈ D.extSet) : u x = 1 := ext ⟨x,h⟩
  have only (t : I) (h : w t = Circle.exp Real.pi) : t = mid := by
    obtain ⟨n,e⟩ := Circle.exp_eq_exp.mp h
    have a : 0 ≤ n := by
      by_contra! bad
      have : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [Real.pi_pos,t.property.1]
    have b : n ≤ 0 := by
      by_contra! bad
      have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.pi_pos,t.property.2]
    rw [le_antisymm b a,Int.cast_zero,zero_mul,add_zero] at e
    apply Subtype.ext
    change t.val = 1/2
    apply (mul_right_inj' Real.two_pi_pos.ne').mp
    linarith
  refine ⟨pullback u,?_,?_⟩
  · intro x y b hx hy avoid
    apply zero_on_slit u b (ex x hx) (ex y hy)
    intro t h
    by_cases m : b t ∈ range D.b
    · obtain ⟨⟨z,s⟩,e⟩ := m
      rw [← e,bandEq] at h
      exact avoid t ⟨z,(only s h) ▸ e⟩
    · have e := only 0 ((show w 0 = 1 by simp [w]).trans
        ((ex _ (Or.inl (Or.inl m))).symm.trans h))
      have a := congrArg Subtype.val e
      norm_num [mid] at a
  · intro z
    have a : u (D.b (z,0)) = 1 := ex _ (D.edge false z).property
    have b : u (D.b (z,1)) = 1 := ex _ (D.edge true z).property
    change (index u (fun t => D.b (z,t)) : ZMod 2) = _
    rw [index_eq u (p:=fun t => D.b (z,t)) ⟨fun t => 2*Real.pi*t.val,by fun_prop⟩
      (fun t => (bandEq z t).symm) 1 (by simp [angle,a,b]),Int.cast_one]

theorem DoubleCap.nonzero {g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) (hg : Simple g) :
    ∃ (L : Path (D.b (1,0)) (D.b (1,0))) (c : Cocycle S),
      Disjoint (range L) (range g) ∧ c.eval L = 1 ∧
      ∀ T : List (Tile S), ¬ Fills T L := by
  obtain ⟨a,ha⟩ := h.return_path D hg
  let u : Path (D.b (1,0)) (D.b (1,1)) :=
    ⟨⟨fun t => D.b (1,t),D.b.continuous.comp (continuous_const.prodMk continuous_id)⟩,rfl,rfl⟩
  let b : Path (D.b (1,1)) (D.b (1,0)) := a.symm
  have miss (s) : b s ∉ D.level mid ∪ range g := ha (σ s)
  obtain ⟨c,zero,one⟩ := D.core_dual
  have e : c.eval (u.trans b) = 1 := by
    rw [split_loop,zero _ _ b (D.edge true 1).property (D.edge false 1).property
      (fun t m => miss t (Or.inl m)),add_zero]
    exact one 1
  refine ⟨u.trans b,c,?_,e,fun T fill => one_ne_zero (e.symm.trans (vanishes fill c))⟩
  rw [Path.trans_range,disjoint_union_left]
  exact ⟨out.mono_left (by rintro _ ⟨s,rfl⟩; exact mem_range_self (1,s)),
    disjoint_left.mpr (by rintro _ ⟨s,rfl⟩ m; exact miss s (Or.inr m))⟩
end Cut
end Surface.Epstein
end
#print axioms Surface.Epstein.Cut.DoubleCap.nonzero
