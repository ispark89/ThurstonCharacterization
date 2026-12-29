/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SphereMRMT

@[expose] public section
open Set Filter Topology Complex Function
open scoped ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface

private theorem mirror_line {H : ℝ} {f : ℂ ≃ₜ ℂ} {c : ℂ}
    (ref : ∀ z, f (conj z + H * I) = conj (f z) + c) (z : ℂ) :
    z.im = H/2 ↔ (f z).im = c.im / 2 := by
  have fixed (w : ℂ) : conj w + H * I = w ↔ w.im = H/2 := by
    rw [Complex.ext_iff]
    simp
    constructor <;> intro h <;> linarith
  have cr : c.re = 0 := by
    let w : ℂ := ↑(H/2) * I
    have e := ref w
    rw [(fixed _).mpr (by simp [w])] at e
    simpa using (congrArg Complex.re e).symm
  rw [← fixed,← f.injective.eq_iff,ref,Complex.ext_iff]
  simp [cr]
  constructor <;> intro h <;> linarith

private theorem inside_lines {u v a b : ℝ} {f : ℂ ≃ₜ ℂ}
    (lo : ∀ z, z.im = u ↔ (f z).im = a) (hi : ∀ z, z.im = v ↔ (f z).im = b)
    {z : ℂ} (hz : z.im ∈ Ioo u v) :
    (f z).im ∈ Ioo a b ∨ (f z).im ∈ Ioo b a := by
  let x : ℂ := u * I
  let y : ℂ := v * I
  have ex : x.im = u := by simp [x]
  have ey : y.im = v := by simp [y]
  have fx := (lo x).mp ex
  have fy := (hi y).mp ey
  have h : u < v := hz.1.trans hz.2
  have zu : z ∈ {w : ℂ | w.im < v} := hz.2
  have xu : x ∈ {w : ℂ | w.im < v} := ex.trans_lt h
  have zv : z ∈ {w : ℂ | u < w.im} := hz.1
  have yv : y ∈ {w : ℂ | u < w.im} := h.trans_eq ey.symm
  have c : Continuous (fun w => (f w).im) := continuous_im.comp f.continuous
  have U := (convex_halfSpace_im_lt v).isPreconnected
  have V := (convex_halfSpace_im_gt u).isPreconnected
  rcases le_total a b with ab|ba
  · left
    constructor
    · by_contra! bad
      obtain ⟨w,hw,e⟩ := V.intermediate_value zv yv c.continuousOn
        (show a ∈ Icc (f z).im (f y).im from ⟨bad,fy.symm ▸ ab⟩)
      exact (ne_of_gt hw) ((lo w).mpr e)
    · by_contra! bad
      obtain ⟨w,hw,e⟩ := U.intermediate_value xu zu c.continuousOn
        (show b ∈ Icc (f x).im (f z).im from ⟨fx.symm ▸ ab,bad⟩)
      exact (ne_of_lt hw) ((hi w).mpr e)
  · right
    constructor
    · by_contra! bad
      obtain ⟨w,hw,e⟩ := U.intermediate_value zu xu c.continuousOn
        (show b ∈ Icc (f z).im (f x).im from ⟨bad,fx.symm ▸ ba⟩)
      exact (ne_of_lt hw) ((hi w).mpr e)
    · by_contra! bad
      obtain ⟨w,hw,e⟩ := V.intermediate_value yv zv c.continuousOn
        (show a ∈ Icc (f y).im (f z).im from ⟨fy.symm ▸ ba,bad⟩)
      exact (ne_of_gt hw) ((lo w).mpr e)

/-- The two reflected lines map to horizontal lines. Recenter the region between
them by translation, allowing either vertical ordering of the image lines. -/
theorem strip_lines {H : ℝ} (hp : 0 < H) {f : ℂ ≃ₜ ℂ} (zero : f 0 = 0)
    (top : ∃ c : ℂ, ∀ z, f (conj z + H * I) = conj (f z) + c)
    (bot : ∃ c : ℂ, ∀ z, f (conj z - H * I) = conj (f z) + c) :
    ∃ (L : ℝ) (b : ℂ), 0 < L ∧ BijOn (fun z => f z + b) (strip H) (strip L) := by
  obtain ⟨c,hc⟩ := bot
  obtain ⟨d,hd⟩ := top
  let a := c.im / 2
  let b := d.im / 2
  have lo : ∀ z, z.im = -(H/2) ↔ (f z).im = a := by
    have h : ∀ z, f (conj z + ↑(-H) * I) = conj (f z) + c := by
      simpa [sub_eq_add_neg] using hc
    simpa only [a,neg_div] using mirror_line h
  have hi : ∀ z, z.im = H/2 ↔ (f z).im = b := mirror_line hd
  have hz : (0 : ℂ).im ∈ Ioo (-(H/2)) (H/2) := by
    simp only [zero_im,mem_Ioo]; constructor <;> linarith
  have diff : b - a ≠ 0 := by
    have h := inside_lines lo hi hz
    rw [zero,zero_im] at h
    rcases h with h|h <;> linarith [h.1,h.2]
  let t : ℂ := -↑((a+b)/2) * I
  have cent (w : ℂ) : w+t ∈ strip |b-a| ↔ w.im ∈ Ioo a b ∨ w.im ∈ Ioo b a := by
    change |(w+t).im| < |b-a| / 2 ↔ _
    rw [add_im,show t.im = -((a+b)/2) by simp [t],abs_lt]
    simp only [mem_Ioo]
    rcases le_total a b with ab|ba
    · rw [abs_of_nonneg (sub_nonneg.mpr ab)]
      constructor
      · rintro ⟨p,q⟩; left; constructor <;> linarith
      · rintro (⟨p,q⟩|⟨p,q⟩) <;> constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr ba)]
      constructor
      · rintro ⟨p,q⟩; right; constructor <;> linarith
      · rintro (⟨p,q⟩|⟨p,q⟩) <;> constructor <;> linarith
  refine ⟨|b-a|,t,abs_pos.mpr diff,?_,?_,?_⟩
  · intro z h
    exact (cent _).mpr (inside_lines lo hi (abs_lt.mp h))
  · exact fun _ _ _ _ e => f.injective (add_right_cancel e)
  intro w hw
  have l : ∀ z, z.im = a ↔ (f.symm z).im = -(H/2) := fun z => by
    rw [lo,f.apply_symm_apply]
  have h : ∀ z, z.im = b ↔ (f.symm z).im = H/2 := fun z => by
    rw [hi,f.apply_symm_apply]
  refine ⟨f.symm (w-t),?_,by simp⟩
  have e := (cent (w-t)).mp (by simpa using hw)
  have p : (f.symm (w-t)).im ∈ Ioo (-(H/2)) (H/2) ∨
      (f.symm (w-t)).im ∈ Ioo (H/2) (-(H/2)) := by
    rcases e with e|e
    · exact inside_lines l h e
    · exact (inside_lines h l e).symm
  exact abs_lt.mpr (p.resolve_right (fun q => by linarith [q.1,q.2]))

end Quasiconformal.AhlforsBers
end
