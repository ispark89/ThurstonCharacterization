/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace.Jordan
public import Foundations.HyperbolicSurfaces.Collar.AxisLift
public import Mathlib.Analysis.Convex.StrictConvexSpace

@[expose] public section
/-! # Alternating endpoints force intersection in the disk

The argument uses the exponential covering (the same logarithm obstruction
as in JordanLog), rather than assuming a Jordan–Schoenflies theorem.
-/
open Set Filter Topology Complex
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Collar

private theorem transport_log {X : Type} [TopologicalSpace X]
    (H : unitInterval × X → ℂ) (cH : Continuous H) (nz : ∀ p, H p ≠ 0)
    (L : X → ℂ) (cL : Continuous L) (start : ∀ x, Complex.exp (L x) = H (0,x)) :
    ∃ B : X → ℂ, Continuous B ∧ ∀ x, Complex.exp (B x) = H (1,x) := by
  let h : ContinuousMap (unitInterval × X) {z : ℂ // z ≠ 0} := ⟨fun p => ⟨H p,nz p⟩,
    cH.subtype_mk _⟩
  let l : ContinuousMap X ℂ := ⟨L,cL⟩
  have base (x : X) : h (0,x) =
      (⟨Complex.exp (l x),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (start x).symm
  let a := Complex.isCoveringMap_exp.liftHomotopy h l base
  refine ⟨fun x => a (1,x),a.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  intro x
  exact congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts h l base) (1,x))

private def squareDen (z : Circle) : ℝ := max |(z.val).re| |(z.val).im|
private def squareX (z : Circle) : ℝ := (z.val).re / squareDen z
private def squareY (z : Circle) : ℝ := (z.val).im / squareDen z

private theorem den_pos (z : Circle) : 0 < squareDen z := by
  by_contra! h
  have x : |(z.val).re| = 0 := le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _)
  have y : |(z.val).im| = 0 := le_antisymm ((le_max_right _ _).trans h) (abs_nonneg _)
  exact Circle.coe_ne_zero z (Complex.ext (abs_eq_zero.mp x) (abs_eq_zero.mp y))

private theorem den_cont : Continuous squareDen := by unfold squareDen; fun_prop
private theorem x_cont : Continuous squareX := (Complex.continuous_re.comp continuous_subtypeVal).div den_cont
  (fun z => (den_pos z).ne')
private theorem y_cont : Continuous squareY := (Complex.continuous_im.comp continuous_subtypeVal).div den_cont
  (fun z => (den_pos z).ne')

private theorem square_bound (z : Circle) : |squareX z| ≤ 1 ∧ |squareY z| ≤ 1 := by
  constructor
  · rw [squareX,abs_div,abs_of_pos (den_pos z),div_le_one (den_pos z)]
    exact le_max_left _ _
  · rw [squareY,abs_div,abs_of_pos (den_pos z),div_le_one (den_pos z)]
    exact le_max_right _ _

private theorem square_wall (z : Circle) :
    squareX z = -1 ∨ squareX z = 1 ∨ squareY z = -1 ∨ squareY z = 1 := by
  have d := den_pos z
  rcases le_total |(z.val).re| |(z.val).im| with h|h
  · have e : |squareY z| = 1 := by
      rw [squareY,abs_div,abs_of_pos d,squareDen,max_eq_right h]
      unfold squareDen at d
      rw [max_eq_right h] at d
      exact div_self d.ne'
    rcases abs_eq (show 0 ≤ (1:ℝ) by norm_num) |>.mp e with e|e
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inr (Or.inl e))
  · have e : |squareX z| = 1 := by
      rw [squareX,abs_div,abs_of_pos d,squareDen,max_eq_left h]
      unfold squareDen at d
      rw [max_eq_left h] at d
      exact div_self d.ne'
    rcases abs_eq (show 0 ≤ (1:ℝ) by norm_num) |>.mp e with e|e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e

private def chord (p q : ℂ) (t : ℝ) : ℂ :=
  ((1-t)/2 : ℝ) • p + ((1+t)/2 : ℝ) • q

private theorem chord_neg (p q : ℂ) : chord p q (-1) = p := by
  norm_num [chord]
private theorem chord_pos (p q : ℂ) : chord p q 1 = q := by
  norm_num [chord]
private theorem chord_cont (p q : ℂ) : Continuous (chord p q) := by
  unfold chord
  fun_prop

private theorem chord_inside {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ne : p ≠ q)
    {t : ℝ} (ht : |t| < 1) : ‖chord p q t‖ < 1 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp ht
  have hp' : normSq p = 1 := by rw [← Complex.sq_norm,hp]; norm_num
  have hq' : normSq q = 1 := by rw [← Complex.sq_norm,hq]; norm_num
  have d : 0 < normSq (p-q) := normSq_pos.mpr (sub_ne_zero.mpr ne)
  have e : normSq (chord p q t) =
      ((1-t)/2)*normSq p + ((1+t)/2)*normSq q -
        ((1-t)/2)*((1+t)/2)*normSq (p-q) := by
    simp only [chord,Complex.real_smul,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      add_zero,Complex.sub_re,Complex.sub_im]
    ring
  rw [hp',hq',← Complex.sq_norm] at e
  have pos := mul_pos (mul_pos (show 0 < (1-t)/2 by linarith)
    (show 0 < (1+t)/2 by linarith)) d
  nlinarith [norm_nonneg (chord p q t)]

private theorem blend_inside {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (t : unitInterval) :
    ‖(1-(t:ℝ)) • a+(t:ℝ) • b‖ < 1 := by
  have h := convex_ball (0:ℂ) 1
    (show a ∈ Metric.ball (0:ℂ) 1 by simpa [Metric.mem_ball] using ha)
    (show b ∈ Metric.ball (0:ℂ) 1 by simpa [Metric.mem_ball] using hb)
    (sub_nonneg.mpr t.property.2) t.property.1 (by ring : (1-(t:ℝ))+(t:ℝ)=1)
  simpa [Metric.mem_ball] using h

private theorem nohit_boundary {A B : ℝ → ℂ} (z : Circle)
    (an : A (-1) = -1) (ap : A 1 = 1)
    (ai : ∀ t, |t| < 1 → ‖A t‖ < 1)
    (bn : (B (-1)).im < 0) (bp : 0 < (B 1).im)
    (bb : ∀ t, |t| < 1 → ‖B t‖ < 1)
    (aend : ∀ t, |t| = 1 → (A t).im = 0)
    (bend : ∀ t, |t| = 1 → ‖B t‖ = 1) :
    A (squareX z) - B (squareY z) ≠ 0 := by
  have hx := (square_bound z).1
  have hy := (square_bound z).2
  intro eq
  have e := sub_eq_zero.mp eq
  rcases hx.eq_or_lt with ex|ex
  · have ax : (A (squareX z)).im = 0 := aend _ ex
    have axn : ‖A (squareX z)‖ = 1 := by
      rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp ex with h|h
      · rw [h,ap,norm_one]
      · rw [h,an,norm_neg,norm_one]
    rw [e] at ax axn
    rcases hy.eq_or_lt with ey|ey
    · rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp ey with h|h
      · rw [h] at ax; linarith
      · rw [h] at ax; linarith
    · exact (bb _ ey).ne axn
  · have ey : |squareY z| = 1 := by
      rcases square_wall z with h|h|h|h
      · rw [h,abs_neg,abs_one] at ex; exact (lt_irrefl _ ex).elim
      · rw [h,abs_one] at ex; exact (lt_irrefl _ ex).elim
      · simp [h]
      · simp [h]
    have h := ai _ ex
    rw [e,bend _ ey] at h
    exact lt_irrefl _ h


/-- Two crosscuts of the disk with alternating endpoints meet. The first
has endpoints −1 and 1, and the second has endpoints in the lower and
upper open semicircles. No regularity or differentiability of either
crosscut is required. -/
theorem disk_crosscuts_intersect (A B : ℝ → ℂ) (ca : Continuous A) (cb : Continuous B)
    (an : A (-1) = -1) (ap : A 1 = 1)
    (ai : ∀ t, |t| < 1 → ‖A t‖ < 1)
    (bn : (B (-1)).im < 0) (bp : 0 < (B 1).im)
    (bnn : ‖B (-1)‖ = 1) (bpn : ‖B 1‖ = 1)
    (bi : ∀ t, |t| < 1 → ‖B t‖ < 1) :
    ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ A s = B t := by
  by_contra! no
  let H (u : unitInterval × Circle) :=
    A ((u.1:ℝ)*squareX u.2) - B ((u.1:ℝ)*squareY u.2)
  have hc : Continuous H := ca.comp (continuous_subtypeVal.comp continuous_fst |>.mul
    (x_cont.comp continuous_snd)) |>.sub
      (cb.comp (continuous_subtypeVal.comp continuous_fst |>.mul (y_cont.comp continuous_snd)))
  have nz (u : unitInterval × Circle) : H u ≠ 0 := by
    have bb := square_bound u.2
    apply sub_ne_zero.mpr
    apply no
    · rw [abs_mul,abs_of_nonneg u.1.property.1]
      exact (mul_le_mul_of_nonneg_left bb.1 u.1.property.1).trans (by simpa using u.1.property.2)
    · rw [abs_mul,abs_of_nonneg u.1.property.1]
      exact (mul_le_mul_of_nonneg_left bb.2 u.1.property.1).trans (by simpa using u.1.property.2)
  have n0 : A 0 - B 0 ≠ 0 := sub_ne_zero.mpr (no 0 0 (by simp) (by simp))
  obtain ⟨L,cL,logL⟩ := transport_log H hc nz (fun _ => Complex.log (A 0-B 0))
    continuous_const (fun z => by simpa [H] using Complex.exp_log n0)
  let C := chord (B (-1)) (B 1)
  have cneg : C (-1) = B (-1) := chord_neg _ _
  have cpos : C 1 = B 1 := chord_pos _ _
  have ci (t : ℝ) (ht : |t| < 1) : ‖C t‖ < 1 := chord_inside bnn bpn
    (fun e => by rw [e] at bn; linarith) ht
  let A' (u : unitInterval) (t : ℝ) := (1-(u:ℝ)) • A t + (u:ℝ) • (t:ℂ)
  let B' (u : unitInterval) (t : ℝ) := (1-(u:ℝ)) • B t + (u:ℝ) • C t
  have a'neg (u) : A' u (-1) = -1 := by
    simp only [A',an,Complex.ofReal_neg,Complex.ofReal_one]
    rw [← add_smul]
    simp
  have a'pos (u) : A' u 1 = 1 := by
    simp only [A',ap,Complex.ofReal_one]
    rw [← add_smul]
    simp
  have b'neg (u) : B' u (-1) = B (-1) := by
    change (1-(u:ℝ)) • B (-1) + (u:ℝ) • C (-1) = B (-1)
    rw [cneg,← add_smul]
    simp
  have b'pos (u) : B' u 1 = B 1 := by
    change (1-(u:ℝ)) • B 1 + (u:ℝ) • C 1 = B 1
    rw [cpos,← add_smul]
    simp
  have a'i (u) (t) (ht : |t| < 1) : ‖A' u t‖ < 1 :=
    blend_inside (ai t ht) (by simpa using ht) u
  have b'i (u) (t) (ht : |t| < 1) : ‖B' u t‖ < 1 :=
    blend_inside (bi t ht) (ci t ht) u
  let F (u : unitInterval × Circle) := A' u.1 (squareX u.2) - B' u.1 (squareY u.2)
  have xx := x_cont.comp (continuous_snd : Continuous (Prod.snd : unitInterval × Circle → Circle))
  have yy := y_cont.comp (continuous_snd : Continuous (Prod.snd : unitInterval × Circle → Circle))
  have tt := continuous_subtypeVal.comp (continuous_fst : Continuous (Prod.fst : unitInterval × Circle → unitInterval))
  have cF : Continuous F :=
    (((continuous_const.sub tt).smul (ca.comp xx)).add
      (tt.smul (Complex.continuous_ofReal.comp xx))).sub
    (((continuous_const.sub tt).smul (cb.comp yy)).add
      (tt.smul ((chord_cont _ _).comp yy)))
  have nF (u : unitInterval × Circle) : F u ≠ 0 := by
    apply nohit_boundary u.2 (a'neg u.1) (a'pos u.1) (a'i u.1)
      (by rw [b'neg]; exact bn) (by rw [b'pos]; exact bp) (b'i u.1)
    · intro t ht
      rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp ht with rfl|rfl <;>
        simp [a'pos,a'neg]
    · intro t ht
      rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp ht with rfl|rfl <;>
        simp [b'pos,b'neg,bnn,bpn]
  obtain ⟨M,cM,logM⟩ := transport_log F cF nF L cL (by intro z; simpa [F,A',B',H] using logL z)
  let B'' (u : unitInterval) (t : ℝ) := (1-(u:ℝ)) • C t + (u:ℝ) • (Complex.I*(t:ℂ))
  let G (u : unitInterval × Circle) := (squareX u.2:ℂ) - B'' u.1 (squareY u.2)
  have cG : Continuous G := (Complex.continuous_ofReal.comp xx).sub
    (((continuous_const.sub tt).smul ((chord_cont _ _).comp yy)).add
      (tt.smul (continuous_const.mul (Complex.continuous_ofReal.comp yy))))
  have gneg (u : unitInterval) : (B'' u (-1)).im < 0 := by
    simp only [B'',cneg,Complex.real_smul,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,add_zero,zero_add,one_mul,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.neg_re,Complex.one_re]
    have h := u.property.1
    have h' := u.property.2
    by_cases e : (u:ℝ) = 1
    · rw [e]; norm_num
    · have hh : 0 < 1-(u:ℝ) := sub_pos.mpr (lt_of_le_of_ne h' e)
      nlinarith [mul_neg_of_pos_of_neg hh bn]
  have gpos (u : unitInterval) : 0 < (B'' u 1).im := by
    simp only [B'',cpos,Complex.real_smul,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,add_zero,zero_add,one_mul,Complex.ofReal_one,
      Complex.one_re]
    have h := u.property.1
    have h' := u.property.2
    by_cases e : (u:ℝ) = 1
    · rw [e]; norm_num
    · have hh : 0 < 1-(u:ℝ) := sub_pos.mpr (lt_of_le_of_ne h' e)
      nlinarith [mul_pos hh bp]
  have nG (u : unitInterval × Circle) : G u ≠ 0 := by
    intro he
    have E := sub_eq_zero.mp he
    change (squareX u.2:ℂ) = B'' u.1 (squareY u.2) at E
    have hy := (square_bound u.2).2
    rcases hy.eq_or_lt with ey|ey
    · have h := congrArg Complex.im E
      simp only [Complex.ofReal_im] at h
      rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp ey with eq|eq
      · rw [eq] at h; linarith [gpos u.1]
      · rw [eq] at h; linarith [gneg u.1]
    · have bx : |squareX u.2| = 1 := by
        rcases square_wall u.2 with h|h|h|h
        · simp [h]
        · simp [h]
        · rw [h,abs_neg,abs_one] at ey; exact (lt_irrefl _ ey).elim
        · rw [h,abs_one] at ey; exact (lt_irrefl _ ey).elim
      have bi' : ‖B'' u.1 (squareY u.2)‖ < 1 := blend_inside (ci _ ey)
        (by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using ey) u.1
      rw [← E,Complex.norm_real,Real.norm_eq_abs,bx] at bi'
      exact (lt_irrefl _ bi')
  obtain ⟨N,cN,logN⟩ := transport_log G cG nG M cM (by intro z; simpa [G,B'',F,A',B'] using logM z)
  let P (z : Circle) := conj (N z) + (Real.log (squareDen z):ℂ)
  have cP : Continuous P := cN.star.add (Complex.continuous_ofReal.comp
    (den_cont.log (fun z => (den_pos z).ne')))
  apply Thurston.Jordan.no_log_on_circle P cP
  intro z
  have h : Complex.exp (N z) = (squareX z:ℂ) - Complex.I*(squareY z:ℂ) := by
    simpa [G,B''] using logN z
  have eq : (squareX z:ℂ) - Complex.I*(squareY z:ℂ) =
      conj (z.val)/(squareDen z:ℂ) := by
    unfold squareX squareY
    push_cast
    rw [← mul_div_assoc, ← sub_div]
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have h' := congrArg conj (h.trans eq)
  change Complex.exp (conj (N z) + (Real.log (squareDen z):ℂ)) = (z.val)
  rw [Complex.exp_add,Complex.exp_conj,← Complex.ofReal_exp,Real.exp_log (den_pos z),h']
  simp [Complex.ofReal_ne_zero.mpr (den_pos z).ne']

/-- Alternating ideal endpoints of two disk crosscuts imply that their
interiors meet, but their interiors cannot have equal images. -/
theorem crosscut_interiors (A B : ℝ → ℂ) (ca : Continuous A) (cb : Continuous B)
    (an : A (-1) = -1) (ap : A 1 = 1)
    (ai : ∀ t, |t| < 1 → ‖A t‖ < 1)
    (bn : (B (-1)).im < 0) (bp : 0 < (B 1).im)
    (bnn : ‖B (-1)‖ = 1) (bpn : ‖B 1‖ = 1)
    (bi : ∀ t, |t| < 1 → ‖B t‖ < 1) :
    ¬ Disjoint (A '' Ioo (-1) 1) (B '' Ioo (-1) 1) ∧
      A '' Ioo (-1) 1 ≠ B '' Ioo (-1) 1 := by
  obtain ⟨s,t,hs,ht,e⟩ := disk_crosscuts_intersect A B ca cb an ap ai bn bp bnn bpn bi
  have si : |s| < 1 := by
    rcases hs.eq_or_lt with h|h
    · have si' : (A s).im = 0 ∧ ‖A s‖ = 1 := by
        rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp h with rfl|rfl <;> simp [an,ap]
      rw [e] at si'
      rcases ht.eq_or_lt with h|h
      · rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp h with rfl|rfl <;>
          linarith [si'.1]
      · exact False.elim ((bi _ h).ne si'.2)
    · exact h
  have ti : |t| < 1 := by
    rcases ht.eq_or_lt with h|h
    · have b : ‖B t‖ = 1 := by
        rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp h with rfl|rfl <;> assumption
      rw [← e] at b
      exact False.elim ((ai _ si).ne b)
    · exact h
  constructor
  · intro d
    exact disjoint_left.mp d (mem_image_of_mem A (abs_lt.mp si))
      ⟨t,abs_lt.mp ti,e.symm⟩
  · intro eq
    have compact : IsCompact (A '' Icc (-1:ℝ) 1) := isCompact_Icc.image ca
    have sub : B '' Ioo (-1:ℝ) 1 ⊆ A '' Icc (-1:ℝ) 1 := by
      rw [← eq]
      exact image_mono Ioo_subset_Icc_self
    have cl : B (-1) ∈ closure (B '' Ioo (-1:ℝ) 1) := by
      apply image_closure_subset_closure_image cb
      apply mem_image_of_mem
      rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
      norm_num
    obtain ⟨t,ht,e⟩ := closure_minimal sub compact.isClosed cl
    have atb : |t| ≤ 1 := abs_le.mpr ht
    rcases atb.eq_or_lt with h|h
    · rcases (abs_eq (show 0 ≤ (1:ℝ) by norm_num)).mp h with rfl|rfl
      · rw [ap] at e
        rw [← e] at bn
        simp at bn
      · rw [an] at e
        rw [← e] at bn
        simp at bn
    · have := ai t h
      rw [e,bnn] at this
      exact lt_irrefl _ this

/-- A simple closed curve's lifted crosscut and any deck translate
cannot have alternating ideal endpoints, assuming continuous
compactifications with the indicated interior images. -/
theorem simple_lift_no_alternation {Y : Type} [TopologicalSpace Y] {p : ℂ → Y}
    (cov : IsCoveringMap (Holonomy.disk.domRestrict p))
    (f : ℝ → Y) (hf : Surface.Curves.Simple f) (u : ℝ → Holonomy.disk) (cu : Continuous u)
    (pr : ∀ t, p (u t) = f t) {m : Holonomy.U} (deck : Holonomy.Deck p m)
    (A B : ℝ → ℂ) (ca : Continuous A) (cb : Continuous B)
    (an : A (-1) = -1) (ap : A 1 = 1)
    (ai : ∀ t, |t| < 1 → ‖A t‖ < 1)
    (bnn : ‖B (-1)‖ = 1) (bpn : ‖B 1‖ = 1)
    (bi : ∀ t, |t| < 1 → ‖B t‖ < 1)
    (ra : A '' Ioo (-1) 1 = range (fun t => (u t).val))
    (rb : B '' Ioo (-1) 1 = range (fun t => m.act (u t))) :
    ¬ ((B (-1)).im < 0 ∧ 0 < (B 1).im) := by
  rintro ⟨bn,bp⟩
  obtain ⟨nd,ne⟩ := crosscut_interiors A B ca cb an ap ai bn bp bnn bpn bi
  rw [ra,rb] at nd ne
  rcases AffineMonodromy.lift_disjoint_or_shift cov f hf u cu pr deck with dis|⟨n,hn⟩
  · exact nd dis.symm
  · apply ne
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s-n,by change m.act (u (s-n)) = (u s).val; rw [hn,sub_add_cancel]⟩
    · rintro ⟨s,rfl⟩
      exact ⟨s+n,(hn s).symm⟩

end Surface.Collar
end
