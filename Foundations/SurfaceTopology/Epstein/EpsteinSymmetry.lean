/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinCount
@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {f g : ℝ → S}
def fiber (u : C(S,Circle)) := u ⁻¹' {Circle.exp Real.pi}
def halfCos (v : ℝ → ℝ) (t : ℝ) := Real.cos (v t/2)
theorem zero_fiber (u : C(S,Circle)) {v : ℝ → ℝ} (hv : ∀ t, Circle.exp (v t) = u (f t)) (t : ℝ) :
    halfCos v t = 0 ↔ f t ∈ fiber u := by
  change Real.cos _ = 0 ↔ u (f t) = Circle.exp Real.pi
  rw [← hv,Real.cos_eq_zero_iff,Circle.exp_eq_exp]
  apply exists_congr
  intro k
  constructor <;> intro h <;> linarith

/-- Test transversality on a lift along the parametrizing line. Changing
the lift can only reverse both signs. -/
def Regular (u : C(S,Circle)) (f : ℝ → S) : Prop :=
  ∃ v : C(ℝ,ℝ), (∀ t, Circle.exp (v t) = u (f t)) ∧ ChangesSign (halfCos v)

theorem lift_parity (u : C(S,Circle)) (hf : Simple f) (v : C(ℝ,ℝ))
    (hv : ∀ t, Circle.exp (v t) = u (f t)) (start : f 0 ∉ fiber u) :
    (pullback u).eval (loop f) = 0 ↔ (0 < halfCos v 0 ↔ 0 < halfCos v 1) := by
  let n := index u (loop f)
  have eq : loop f 1 = loop f 0 := by simpa [loop] using hf.period 0
  have inc := increment u (p:=loop f) ⟨fun t => v t.val,v.continuous.comp continuous_subtypeVal⟩
    (fun t => hv t.val)
  rw [eq,sub_self,zero_add] at inc
  change v 1 - v 0 = n * (2*Real.pi) at inc
  have e : halfCos v 1 = (-1:ℝ)^n * halfCos v 0 := by
    unfold halfCos
    rw [show v 1 / 2 = v 0 / 2 + n * Real.pi by linarith,Real.cos_add_int_mul_pi]
  have nz : halfCos v 0 ≠ 0 := mt (zero_fiber u hv 0).mp start
  change (n : ZMod 2) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,show ((2:ℕ):ℤ) = 2 by rfl,← even_iff_two_dvd,e]
  rcases Int.even_or_odd n with a|a
  · simp [a,a.neg_one_zpow]
  · rw [a.neg_one_zpow,neg_one_mul]
    exact iff_of_false (Int.not_even_iff_odd.mpr a) (by
      intro h
      rcases nz.lt_or_gt with l|l
      · exact l.not_gt (h.mpr (neg_pos.mpr l))
      · exact l.not_gt (neg_pos.mp (h.mp l)))

theorem count (u : C(S,Circle)) (hf : Simple f) (reg : Regular u f)
    (start : f 0 ∉ fiber u) (fin : (range f ∩ fiber u).Finite) :
    (pullback u).eval (loop f) = ((range f ∩ fiber u).ncard : ZMod 2) := by
  obtain ⟨v,hv,cross⟩ := reg
  let H := zeros (halfCos v) 0 1
  have img : f '' H = range f ∩ fiber u := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨mem_range_self _,(zero_fiber u hv s).mp hs.2⟩
    · rintro _ ⟨⟨s,rfl⟩,m⟩
      obtain ⟨a,ha⟩ := covers_I hf.period s
      have ad : f a ∈ fiber u := ha.symm ▸ m
      have endpt : f 1 ∉ fiber u := by rw [hf.period.eq]; exact start
      have pos : 0 < (a:ℝ) := a.property.1.lt_of_ne (fun eq => start (eq.symm ▸ ad))
      have lt : (a:ℝ) < 1 := a.property.2.lt_of_ne (fun eq => endpt (eq ▸ ad))
      exact ⟨a,⟨⟨pos,lt⟩,(zero_fiber u hv _).mpr ad⟩,ha⟩
  have inj : InjOn f H := by
    intro a ha b hb eq
    obtain ⟨n,hn⟩ := hf.inj a b eq
    have low : (-1:ℤ) < n := by
      have : (-1:ℝ) < n := by linarith [ha.1.1,hb.1.2]
      exact_mod_cast this
    have high : n < 1 := by
      have : (n:ℝ) < 1 := by linarith [ha.1.2,hb.1.1]
      exact_mod_cast this
    simpa [show n = 0 by omega] using hn
  have finite : H.Finite := Finite.of_finite_image (img.symm ▸ fin) inj
  have nz : halfCos v 0 ≠ 0 := mt (zero_fiber u hv 0).mp start
  have nz' : halfCos v 1 ≠ 0 := mt (zero_fiber u hv 1).mp (by rw [hf.period.eq]; exact start)
  rw [← img,inj.ncard_image]
  apply (show ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y by decide)
  rw [lift_parity u hf v hv start,ZMod.natCast_eq_zero_iff,← even_iff_two_dvd]
  exact (sign_parity (by unfold halfCos; fun_prop) cross zero_le_one nz nz' finite).symm

theorem symmetry (u w : C(S,Circle)) (hf : Simple f) (hg : Simple g)
    (a : fiber u = range f) (b : fiber w = range g)
    (r : Regular u g) (s : Regular w f)
    (x : g 0 ∉ range f) (y : f 0 ∉ range g) (fin : (range f ∩ range g).Finite) :
    (pullback u).eval (loop g) = (pullback w).eval (loop f) := by
  rw [count u hg r (by rwa [a]) (by rw [a,inter_comm]; exact fin),
    count w hf s (by rwa [b]) (by rwa [b]),a,b,inter_comm]
end Surface.Epstein.ModTwo
end
#print axioms Surface.Epstein.ModTwo.symmetry
