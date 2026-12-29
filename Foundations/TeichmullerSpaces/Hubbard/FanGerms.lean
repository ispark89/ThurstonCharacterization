/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FanFold

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat RiemannSurface.Flat.ConeFan
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
namespace Fan
variable {m : ℕ} {K : ℝ}
theorem sign_prev (i : Axis m) :
    (-1:ℂ)^(i-1:Axis m).val = -(-1:ℂ)^i.val := by
  by_cases h : Even i.val
  · have odd := Nat.not_even_iff_odd.mp (mt (prev_parity i).mp (not_not.mpr h))
    rw [h.neg_one_pow,odd.neg_one_pow]
  rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,((prev_parity i).mpr h).neg_one_pow,neg_neg]

theorem axis_distance (_kp : 0 < K) (i : Axis m) {s : ℂ} (ss : s^2 = (-1:ℂ)^i.val)
    (z : ℂ) :
    max (weight K i * |(s*z).re|) (weight K (i+1) * |(s*z).im|) =
      max |z.re| (1/K*|z.im|) := by
  by_cases h : Even i.val
  · have e := (even_flip i).not.mpr (not_not.mpr h)
    rw [h.neg_one_pow] at ss
    rcases sq_eq_one_iff.mp ss with rfl|rfl <;> simp [weight,h,e]
  have e := (even_flip i).mpr h
  rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,← I_sq] at ss
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ss with rfl|rfl <;> simp [weight,h,e,max_comm]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X} {q : QuadraticDifferential P} {p : X} (L : LocalFan q p) {r : ℝ}
  {D : Set ℂ} {f : ℂ → X}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem near_face (lt : 2*r < L.R) (j : Axis L.order) {w : ℂ} (h : w ∈ square r)
    {U : Set X} (un : U ∈ 𝓝 (L.g j w)) :
    ∀ᶠ v in 𝓝 w, v ∈ square r → L.g j v ∈ U := by
  apply eventually_nhdsWithin_iff.mp
  exact (L.ct j).mono (square_subset_triangle lt.le) w h un

omit [T2Space X] in
theorem folded_germ (kp : 0 < K) (lt : 2*r < L.R) (op : IsOpen D)
    (nf : NaturalDevelopment q D f) (h0 : (0:ℂ) ∈ D) (ne : f 0 ≠ p)
    (inside : f 0 ∈ domain L (r/2)) :
    ∃ (i : Axis L.order) (w s : ℂ), s^2 = (-1:ℂ)^i.val ∧
      ∀ᶠ z in 𝓝 (0:ℂ), 0 < (w+s*z).re ∧ toCone L K r (f z) = fold K i (w+s*z) := by
  obtain ⟨j,a,ha,eq⟩ := mem_iUnion.mp inside
  obtain ⟨i,w,hw,h,ew,_⟩ := normalize L K j ha
  have fw := eq.symm.trans ew
  have wr := h.resolve_left (fun e => ne (by rw [fw,e,L.apex]))
  have rp : 0 < r := by linarith [hw.1.2]
  have hw' : w ∈ square r :=
    ⟨⟨wr.le,hw.1.2.trans (half_le_self rp.le)⟩,⟨hw.2.1,hw.2.2.trans (half_le_self rp.le)⟩⟩
  obtain ⟨C,_,model⟩ := L.model
  have wt := square_subset_triangle lt.le hw'
  have src : f 0 ∈ C.surfaceDomain := by rw [fw]; exact (model _ _ wt).1
  obtain ⟨c,sq⟩ := cone_germ C op nf h0 src ne
  obtain ⟨U,nu,inj⟩ := square_inj C src (C.squaredCoord_ne_zero src ne)
  have nz : w ≠ 0 := by intro e; simp [e] at wr
  let b := -c / w
  have cs : b*w = -c := div_mul_cancel₀ _ nz
  have bs : b^2 = (-1:ℂ)^i.val := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    rw [← mul_pow,cs,← (model i w wt).2,← fw,sq.self_of_nhds,zero_sub]
  have bn : b ≠ 0 := by intro e; simp [e] at bs; exact (pow_ne_zero i.val (show (-1:ℂ) ≠ 0 by norm_num)) bs.symm
  let s := b⁻¹
  have ss : s^2 = (-1:ℂ)^i.val := by unfold s; rw [inv_pow,bs,← inv_pow]; simp
  let v := fun z : ℂ => w+s*z
  have td : Tendsto v (𝓝 (0:ℂ)) (𝓝 w) := by
    simpa [v] using (show Continuous v by unfold v; fun_prop).continuousAt (x := 0) |>.tendsto
  have identity (z : ℂ) : (-1:ℂ)^i.val * (v z)^2 = (z-c)^2 := by
    have h : b * v z = z - c := by unfold v s; rw [mul_add,cs,← mul_assoc,mul_inv_cancel₀ bn]; ring
    rw [← bs,← mul_pow,h]
  have aux : ∀ᶠ z in 𝓝 w, z ∈ square r → L.g i z ∈ U :=
    near_face L lt i hw' (by rwa [← fw])
  have neg : ∀ᶠ z in 𝓝 w, z.im < 0 → I*z ∈ square r → L.g (i-1) (I*z) ∈ U := by
    rcases hw.2.1.eq_or_lt with e|e
    · have wi : w = (w.re:ℂ) := by apply Complex.ext <;> simp [← e]
      have ei : L.g (i-1) (I*w) = f 0 := by
        calc
          _ = L.g (i-1) (I*(w.re:ℂ)) := congrArg _ (congrArg (I * ·) wi)
          _ = L.g i (w.re:ℂ) := by rw [L.cyclic _ _ wr.le,sub_add_cancel]
          _ = f 0 := by rw [← wi,← fw]
      have ih : I*w ∈ square r := by
        simp [square,← e,rp.le,wr.le,hw'.1.2]
      have near := near_face L lt (i-1) ih (by rwa [ei])
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually near] with z h _
      exact h
    filter_upwards [continuous_im.continuousAt (x := w) (lt_mem_nhds e)] with z h l
    exact (l.not_ge (le_of_lt h)).elim
  refine ⟨i,w,s,ss,?_⟩
  have box : ∀ᶠ z in 𝓝 w, 0 < z.re ∧ z.re < r ∧ -r < z.im ∧ z.im < r := by
    exact ((continuous_re.continuousAt (x := w)).eventually (lt_mem_nhds wr : ∀ᶠ u in 𝓝 w.re, 0 < u)).and
      (((continuous_re.continuousAt (x := w)).eventually
        (gt_mem_nhds (show w.re < r by linarith [hw.1.2]) : ∀ᶠ u in 𝓝 w.re, u < r)).and
       ((continuous_im.continuousAt (x := w)).eventually
        (isOpen_Ioo.eventually_mem (show w.im ∈ Ioo (-r) r from
          ⟨by linarith [hw.2.1],by linarith [hw.2.2]⟩))))
  filter_upwards [td.eventually box,td.eventually aux,td.eventually neg,sq,
    nf.hol.continuousOn.continuousAt (op.mem_nhds h0) nu] with z h a n l fz
  refine ⟨h.1,?_⟩
  change toCone L K r (f z) = fold K i (v z)
  unfold fold
  split
  next hy =>
    have zh : v z ∈ square r := ⟨⟨h.1.le,h.2.1.le⟩,⟨hy,h.2.2.2.le⟩⟩
    have m := inj fz (a zh) (by rw [l,(model _ _ (square_subset_triangle lt.le zh)).2,identity])
    rw [m,cone_face L kp lt i zh]
  next hy =>
    have zh : I*v z ∈ square r := by
      simpa [square,neg_le] using
        (And.intro (show -(v z).im ∈ Icc 0 r from ⟨by linarith,by linarith [h.2.2.1]⟩)
          (show (v z).re ∈ Icc 0 r from ⟨h.1.le,h.2.1.le⟩))
    have m := inj fz (n (lt_of_not_ge hy) zh) (by
      rw [l,(model _ _ (square_subset_triangle lt.le zh)).2,sign_prev,mul_pow,I_sq,← identity]; ring)
    rw [m,cone_face L kp lt _ zh]

omit [T2Space X] in
theorem flat_chart (kp : 0 < K) (lt : 2*r < L.R) (op : IsOpen D)
    (nf : NaturalDevelopment q D f) (h0 : (0:ℂ) ∈ D) (ne : f 0 ≠ p)
    (inside : f 0 ∈ domain L (r/2)) :
    ∀ᶠ z in 𝓝 ((0,0) : ℂ × ℂ),
      dist (toCone L K r (f z.1)) (toCone L K r (f z.2)) =
        max |(z.1-z.2).re| (1/K*|(z.1-z.2).im|) ∧
      FlagCone.mid (toCone L K r (f z.1)) (toCone L K r (f z.2)) =
        toCone L K r (f ((z.1+z.2)/2)) := by
  obtain ⟨i,w,s,ss,ev⟩ := folded_germ L kp lt op nf h0 ne inside
  have ct : Tendsto (fun z : ℂ × ℂ => (z.1+z.2)/2) (𝓝 ((0,0):ℂ × ℂ)) (𝓝 (0:ℂ)) := by
    simpa using (show Continuous (fun z : ℂ × ℂ => (z.1+z.2)/2) by fun_prop).continuousAt
      (x := ((0,0):ℂ × ℂ)) |>.tendsto
  filter_upwards [ct.eventually ev,(continuous_fst.continuousAt (x := ((0,0):ℂ × ℂ))).eventually ev,
    (continuous_snd.continuousAt (x := ((0,0):ℂ × ℂ))).eventually ev] with z c a b
  simp only [a.2,b.2,c.2]
  constructor
  · rw [fold_dist kp _ a.1.le b.1.le,← axis_distance kp i ss]
    simp [mul_sub]
  rw [fold_mid kp _ a.1.le b.1.le]
  congr 1
  ring
end Fan
end Teichmuller.Hubbard
