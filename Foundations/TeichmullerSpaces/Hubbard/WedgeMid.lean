/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.WedgeAxes

@[expose] public section
open Set Filter Topology Complex
noncomputable section
namespace Teichmuller.Hubbard
namespace Wedge
open Axis
variable {C : Prop} {Z : Set ℂ} {K σ τ : ℝ}

def point (a b : ℝ) (h : C → 0 ≤ a ∨ 0 ≤ b) : Cone C where
  val := fun
    | east => max 0 a
    | north => max 0 b
    | west => max 0 (-a)
    | south => max 0 (-b)
  nonneg i := by cases i <;> exact le_max_left _ _
  flag i j r := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨c,rfl,rfl⟩
    · rcases le_total a 0 with l|l
      · exact Or.inl (max_eq_left l)
      exact Or.inr (max_eq_left (neg_nonpos.mpr l))
    · rcases le_total b 0 with l|l
      · exact Or.inl (max_eq_left l)
      exact Or.inr (max_eq_left (neg_nonpos.mpr l))
    exact (h c).imp (fun l => max_eq_left (neg_nonpos.mpr l)) (fun l => max_eq_left (neg_nonpos.mpr l))

@[simp] theorem point_x (a b : ℝ) (h : C → 0 ≤ a ∨ 0 ≤ b) : X (point a b h) = a := by
  simp only [point,X,max_def]; split_ifs <;> linarith

@[simp] theorem point_y (a b : ℝ) (h : C → 0 ≤ a ∨ 0 ≤ b) : Y (point a b h) = b := by
  simp only [point,Y,max_def]; split_ifs <;> linarith

theorem inj {x y : Cone C} (a : X x = X y) (b : Y x = Y y) : x = y := by
  ext i
  cases i with
  | east => rw [← recover_e,← recover_e,a]
  | north => rw [← recover_n,← recover_n,b]
  | west => rw [← recover_w,← recover_w,a]
  | south => rw [← recover_s,← recover_s,b]

theorem near {A : Type} [TopologicalSpace A] {f : A → Cone C}
    (cx : Continuous (X ∘ f)) (cy : Continuous (Y ∘ f)) (u : A)
    (h : ¬ C ∨ X (f u) ≠ 0 ∨ Y (f u) ≠ 0) :
    ∃ U ∈ 𝓝 u, ∀ x ∈ U, ∀ y ∈ U, Together (f x) (f y) := by
  by_cases c : C
  case neg => exact ⟨univ,univ_mem,fun _ _ _ _ => Or.inl c⟩
  have a (p : 0 < X (f u)) : ∀ᶠ v in 𝓝 u, 0 ≤ X (f v) :=
    (cx.continuousAt.eventually (eventually_gt_nhds p)).mono fun _ h => h.le
  have b (p : 0 < Y (f u)) : ∀ᶠ v in 𝓝 u, 0 ≤ Y (f v) :=
    (cy.continuousAt.eventually (eventually_gt_nhds p)).mono fun _ h => h.le
  have l : (∀ᶠ v in 𝓝 u, 0 ≤ X (f v)) ∨ (∀ᶠ v in 𝓝 u, 0 ≤ Y (f v)) := by
    rcases h.resolve_left (not_not.mpr c) with m|m
    · rcases m.lt_or_gt with m|m
      · right
        filter_upwards [cx.continuousAt (x := u) (gt_mem_nhds m)] with v hv
        exact (wedge (f v) c).resolve_left (not_le.mpr hv)
      exact Or.inl (a m)
    rcases m.lt_or_gt with m|m
    · left
      filter_upwards [cy.continuousAt (x := u) (gt_mem_nhds m)] with v hv
      exact (wedge (f v) c).resolve_right (not_le.mpr hv)
    exact Or.inr (b m)
  rcases l with m|m
  · exact ⟨_,m,fun _ x _ y => Or.inr (.inl ⟨x,y⟩)⟩
  exact ⟨_,m,fun _ x _ y => Or.inr (.inr ⟨x,y⟩)⟩

theorem cont {A : Type} [TopologicalSpace A] {f : A → Cone C}
    (cx : Continuous (X ∘ f)) (cy : Continuous (Y ∘ f)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have m : ∀ᶠ y in 𝓝 x, Together (f y) (f x) := by
    by_cases n : ¬ C ∨ X (f x) ≠ 0 ∨ Y (f x) ≠ 0
    · obtain ⟨U,u,h⟩ := near cx cy x n
      filter_upwards [u] with y hy
      exact h _ hy _ (mem_of_mem_nhds u)
    push Not at n
    exact Eventually.of_forall fun y => Or.inr ((wedge (f y) n.1).imp
      (fun p => ⟨p,n.2.1.ge⟩) (fun p => ⟨p,n.2.2.ge⟩))
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have ct : Continuous (fun y => max |(X ∘ f) y - X (f x)| |(Y ∘ f) y - Y (f x)|) :=
    (cx.sub continuous_const).abs.max (cy.sub continuous_const).abs
  refine (show Tendsto _ (𝓝 x) (𝓝 (0:ℝ)) from ?_).congr' (m.mono fun _ h => (local_dist _ _ h).symm)
  simpa using ct.continuousAt (x := x) |>.tendsto
end Wedge

open Wedge

theorem wedge_mid {K : ℝ} (kp : 0 < K) (σ τ : ℝ) (hs : σ=1 ∨ σ= -1) (ht : τ=1 ∨ τ= -1)
    (Z : Set ℂ) (corner : Prop)
    (cases : (corner ∧ Z = {u : ℂ | 0 ≤ σ*u.re ∨ 0 ≤ τ*u.im}) ∨
      Z = {u : ℂ | 0 ≤ σ*u.re} ∨ Z = {u : ℂ | 0 ≤ τ*u.im} ∨ Z = Set.univ) :
    ∃ (d : ↥Z → ↥Z → ℝ) (m : ↥Z → ↥Z → ↥Z), LocalMid d m Set.univ ∧
      (∀ x : ↥Z, (x.val ≠ 0 ∨ ¬corner) → ∃ V ∈ 𝓝 x, ∀ u ∈ V, ∀ v ∈ V,
        d u v = max |(u.val-v.val).re| (1/K*|(u.val-v.val).im|) ∧
        (m u v).val = (u.val+v.val)/2) := by
  let C := corner ∧ Z = {u : ℂ | 0 ≤ σ*u.re ∨ 0 ≤ τ*u.im}
  let a := fun u : ℂ => σ*u.re
  let b := fun u : ℂ => (1/K)*(τ*u.im)
  let g := fun p : Cone C => xy (σ*X p) (τ*(K*Y p))
  have gx (p : Cone C) : a (g p) = X p := by
    rcases hs with rfl|rfl <;> simp [a,g,xy]
  have gy (p : Cone C) : b (g p) = Y p := by
    rcases ht with rfl|rfl <;> simp [b,g,xy,kp.ne']
  have kp' : 0 < 1/K := by positivity
  have sign (u : ℂ) : 0 ≤ b u ↔ 0 ≤ τ*u.im :=
    mul_nonneg_iff_of_pos_left kp'
  have xyid {u v : ℂ} (h : a u = a v) (k : b u = b v) : u = v := by
    apply Complex.ext
    · exact mul_left_cancel₀ (by rcases hs with rfl|rfl <;> norm_num : σ ≠ 0) h
    exact mul_left_cancel₀ (by rcases ht with rfl|rfl <;> norm_num : τ ≠ 0) (mul_left_cancel₀ kp'.ne' k)
  have valid (u : Z) (h : C) : 0 ≤ a u ∨ 0 ≤ b u := by
    rw [sign]
    exact (show u.val ∈ {v : ℂ | 0 ≤ σ*v.re ∨ 0 ≤ τ*v.im} from h.2 ▸ u.property)
  let f := fun u : Z => point _ _ (valid u)
  have fx (u : Z) : X (f u) = a u := point_x _ _ _
  have fy (u : Z) : Y (f u) = b u := point_y _ _ _
  have inv (u : Z) : g (f u) = u.val := xyid ((gx _).trans (fx u)) ((gy _).trans (fy u))
  have ix : Function.Injective f := fun u v h =>
    Subtype.ext ((inv u).symm.trans ((congrArg g h).trans (inv v)))
  let M := fun u v : Z => (f u).mid (f v)
  have preserve (u v : Z) : g (M u v) ∈ Z := by
    by_cases c : C
    · rw [c.2]
      change 0 ≤ a (g (M u v)) ∨ _
      rw [← sign,gx,gy]; exact wedge _ c
    have l := local_avg (f u) (f v) (Or.inl c)
    rcases cases.resolve_left c with h|h|h
    · have j (x : Z) : 0 ≤ a x := show x.val ∈ {u : ℂ | 0 ≤ σ*u.re} from h ▸ x.property
      rw [h]
      change 0 ≤ a (g (M u v))
      rw [gx,l.1,fx,fx]; exact div_nonneg (add_nonneg (j u) (j v)) (by norm_num)
    · have j (x : Z) : 0 ≤ b x := (sign _).mpr
        (show x.val ∈ {u : ℂ | 0 ≤ τ*u.im} from h ▸ x.property)
      rw [h]
      change 0 ≤ τ * (g (M u v)).im
      rw [← sign,gy,l.2,fy,fy]; exact div_nonneg (add_nonneg (j u) (j v)) (by norm_num)
    rw [h]; exact mem_univ _
  let m := fun u v : Z => (⟨g (M u v),preserve u v⟩ : Z)
  let d := fun u v => dist (f u) (f v)
  have fm (u v : Z) : f (m u v) = M u v :=
    Wedge.inj ((fx _).trans (gx _)) ((fy _).trans (gy _))
  have cx : Continuous (X ∘ f) := by
    rw [show X ∘ f = fun u => a u.val from funext fx]
    unfold a; fun_prop
  have cy : Continuous (Y ∘ f) := by
    rw [show Y ∘ f = fun u => b u.val from funext fy]
    unfold b; fun_prop
  have cf := Wedge.cont cx cy
  have cg : Continuous g := by
    have xct := cont_X (C := C)
    have yct := cont_Y (C := C)
    unfold g xy; fun_prop
  have cm : Continuous (Function.uncurry m) := by
    apply Continuous.subtype_mk
    exact cg.comp (FlagCone.continuous_mid.comp
      ((cf.comp continuous_fst).prodMk (cf.comp continuous_snd)))
  refine ⟨d,m,⟨fun _ _ _ _ => dist_nonneg,fun _ _ => dist_self _,fun _ _ _ _ => dist_comm _ _,
    fun _ _ _ _ ne => dist_pos.mpr (ix.ne ne),
    ((cf.comp continuous_fst).dist (cf.comp continuous_snd)).continuousOn,
    fun _ _ => cm.continuousAt,fun _ _ _ _ _ _ => dist_triangle _ _ _,?_,?_⟩,?_⟩
  · intro u _
    apply ix
    rw [fm]; exact FlagCone.mid_self _
  · intro u _ v _ w _ t _
    unfold d
    rw [fm,fm]; exact FlagCone.mid_dist_le _ _ _ _
  intro x h
  have notzero : ¬ C ∨ X (f x) ≠ 0 ∨ Y (f x) ≠ 0 := by
    by_contra! bad
    have e : x.val = 0 := xyid (by rw [← fx,bad.2.1]; simp [a]) (by rw [← fy,bad.2.2]; simp [b])
    exact h.elim (fun l => l e) (fun l => l bad.1.1)
  obtain ⟨V,nh,together⟩ := Wedge.near cx cy x notzero
  refine ⟨V,nh,?_⟩
  intro u hu v hv
  have w := together _ hu _ hv
  constructor
  · unfold d
    rw [local_dist _ _ w,fx,fx,fy,fy]
    unfold a b
    rw [← mul_sub,← mul_sub,← mul_sub,abs_mul,abs_mul (1/K),abs_mul τ,abs_of_pos kp']
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp
  have e := local_avg _ _ w
  change g ((f u).mid (f v)) = _
  apply xyid
  · rw [gx,e.1,fx,fx]
    simp [a]; ring
  rw [gy,e.2,fy,fy]
  simp [b]; ring
end Teichmuller.Hubbard
