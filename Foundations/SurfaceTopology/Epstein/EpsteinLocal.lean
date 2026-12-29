/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRims
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {f g : ℝ → S}

/-- Both sides of the negative real axis occur arbitrarily close to
every hit. This uses the defining map directly, without a chosen lift. -/
def Straddles (u : C(S,Circle)) (f : ℝ → S) :=
  ∀ t, f t ∈ fiber u → ∀ W ∈ 𝓝 t, (∃ a ∈ W, (u (f a) : ℂ).im < 0) ∧
    ∃ b ∈ W, 0 < (u (f b) : ℂ).im

theorem regular_of_straddles (u : C(S,Circle)) (hf : Continuous f)
    (h : Straddles u f) : Regular u f := by
  obtain ⟨v,⟨_,hv⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨u ∘ f,u.continuous.comp hf⟩ : C(ℝ,Circle)) 0 _ (Circle.exp_arg _)
  have e (t) : Circle.exp (v t) = u (f t) := congrFun hv t
  refine ⟨v,e,?_⟩
  intro t hit a b lo hi
  let k (s : ℝ) := 2 * Real.sin (v s / 2)
  have ck : Continuous k := by unfold k; fun_prop
  have ne : k t ≠ 0 := by
    change Real.cos (v t / 2) = 0 at hit
    unfold k
    intro m
    nlinarith [Real.sin_sq_add_cos_sq (v t/2)]
  have im (s) : (u (f s) : ℂ).im = k s * halfCos v s := by
    rw [← e,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    exact (congrArg Real.sin (show v s = 2 * (v s/2) by ring)).trans (Real.sin_two_mul _)
  have meet := h t ((zero_fiber u e t).mp hit)
  rcases ne.lt_or_gt with n|n
  · obtain ⟨⟨x,hx,l⟩,⟨y,hy,r⟩⟩ := meet (Ioo a b ∩ {s | k s < 0})
      (Filter.inter_mem (Ioo_mem_nhds lo hi) ((isOpen_lt ck continuous_const).mem_nhds n))
    rw [im] at l r
    exact ⟨⟨y,hy.1,lt_of_not_ge (fun z => r.not_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hy.2) z))⟩,
      ⟨x,hx.1,lt_of_not_ge (fun z => l.not_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hx.2) z))⟩⟩
  · obtain ⟨⟨x,hx,l⟩,⟨y,hy,r⟩⟩ := meet (Ioo a b ∩ {s | 0 < k s})
      (Filter.inter_mem (Ioo_mem_nhds lo hi) ((isOpen_lt continuous_const ck).mem_nhds n))
    rw [im] at l r
    exact ⟨⟨x,hx.1,lt_of_not_ge (fun z => l.not_ge (mul_nonneg (le_of_lt hx.2) z))⟩,
      ⟨y,hy.1,(mul_pos_iff_of_pos_left hy.2).mp r⟩⟩

theorem geometric_symmetry (u w : C(S,Circle)) (hf : Simple f) (hg : Simple g)
    (a : fiber u = range f) (b : fiber w = range g)
    (r : Straddles u g) (s : Straddles w f)
    (x : g 0 ∉ range f) (y : f 0 ∉ range g) (fin : (range f ∩ range g).Finite) :
    (pullback u).eval (loop g) = (pullback w).eval (loop f) :=
  symmetry u w hf hg a b (regular_of_straddles u hg.cont r)
    (regular_of_straddles w hf.cont s) x y fin

theorem shift_eval (c : Cocycle S) (hg : Simple g) (s : ℝ) :
    c.eval (fun t : I => g (s+t.val)) = c.eval (loop g) := by
  let H : Tile S := ⟨fun z => g (s*z.1.val+z.2.val),hg.cont.comp (by fun_prop)⟩
  have a := c.closed H
  have b : (fun t => H (t,0)) = (fun t => H (t,1)) := by
    funext t
    change g (s*t.val+0) = g (s*t.val+1)
    rw [add_zero,hg.period]
  unfold boundary at a
  rw [b,twice,add_zero] at a
  change _ = c.eval (fun t : I => g t.val)
  simpa [H] using (cancel a).symm

theorem one_hit_values (u : C(S,Circle)) (hf : Simple f) (hg : Simple g)
    (r : Straddles u f) {p : S}
    (one : range f ∩ fiber u = {p}) (off : Disjoint (range g) (fiber u)) :
    (pullback u).eval (loop f) = 1 ∧ (pullback u).eval (loop g) = 0 := by
  have ex : ∃ s, f s ≠ p := by
    by_contra! all
    obtain ⟨n,hn⟩ := hf.inj 0 (1/2) ((all 0).trans (all _).symm)
    have a : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have b : n < 0 := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
    omega
  obtain ⟨s,ns⟩ := ex
  let a (t) := f (s+t)
  have sa : Simple a := by
    refine ⟨hf.cont.comp (continuous_const.add continuous_id),?_,?_⟩
    · intro t; unfold a; rw [← add_assoc,hf.period]
    · intro x y h
      obtain ⟨n,e⟩ := hf.inj _ _ h
      exact ⟨n,by linarith⟩
  have img : range a = range f := by
    ext y
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨s+t,rfl⟩,by rintro ⟨t,rfl⟩; exact ⟨t-s,by simp [a]⟩⟩
  have ra : Straddles u a := by
    intro t h W hw
    have m : (fun z => z-s) ⁻¹' W ∈ 𝓝 (s+t) := by
      apply (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      simpa using hw
    obtain ⟨⟨x,hx,l⟩,⟨y,hy,k⟩⟩ := r (s+t) h _ m
    exact ⟨⟨x-s,hx,by simpa [a] using l⟩,⟨y-s,hy,by simpa [a] using k⟩⟩
  have no : a 0 ∉ fiber u := by
    intro h
    have w : a 0 ∈ range f ∩ fiber u := ⟨img ▸ mem_range_self _,h⟩
    rw [one,mem_singleton_iff] at w
    exact ns (by simpa [a] using w)
  have val := count u sa (regular_of_straddles u sa.cont ra) no (by rw [img,one]; exact finite_singleton _)
  have rg : Straddles u g := fun t h => (disjoint_left.mp off (mem_range_self t) h).elim
  have emp := disjoint_iff_inter_eq_empty.mp off
  have zero := count u hg (regular_of_straddles u hg.cont rg)
    (disjoint_left.mp off (mem_range_self _)) (by rw [emp]; exact finite_empty)
  rw [emp,ncard_empty,Nat.cast_zero] at zero
  rw [img,one,ncard_singleton,Nat.cast_one] at val
  exact ⟨(shift_eval (pullback u) hf s).symm.trans val,zero⟩

theorem one_hit_obstruction (u : C(S,Circle)) (hf : Simple f) (hg : Simple g)
    (free : Free ∅ f g) (r : Straddles u f) {p : S}
    (one : range f ∩ fiber u = {p}) (off : Disjoint (range g) (fiber u)) : False := by
  obtain ⟨a,b⟩ := one_hit_values u hf hg r one off
  exact one_ne_zero (a.symm.trans ((invariant (pullback u) hg free).trans b))
end Surface.Epstein.ModTwo
end
open Surface.Epstein.ModTwo
#print axioms geometric_symmetry
#print axioms one_hit_obstruction
