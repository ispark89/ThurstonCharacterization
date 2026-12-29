/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.SimpleCurves
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] {f : ℝ → S} {u : ℝ → ℝ}

private def blend (u : ℝ → ℝ) (s : I) (t : ℝ) : ℝ :=
  (1 - (s:ℝ))*t + (s:ℝ)*u t

private theorem blend_mono (inc : StrictMono u) (s : I) : StrictMono (blend u s) := by
  intro x y h
  rcases s.property.1.eq_or_lt with a|a
  · simpa [blend,← a] using h
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr s.property.2))
      (mul_lt_mul_of_pos_left (inc h) a)

private theorem blend_shift (p : ∀ t, u (t+1) = u t + 1) (s : I) (x : ℝ) (n : ℤ) :
    blend u s (x + n) = blend u s x + n := by
  have per : Periodic (fun t => u t - t) 1 := by
    intro t
    simp only [p]
    ring
  have eq := per.zsmul n x
  simp only [zsmul_eq_mul,mul_one] at eq
  unfold blend
  rw [show u (x+n) = u x + n by linarith]
  ring

private theorem blend_surj (cu : Continuous u) (p : ∀ t, u (t+1) = u t + 1)
    (s : I) : Surjective (blend u s) := by
  intro x
  let n := ⌊x - blend u s 0⌋
  have c : Continuous (blend u s) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul cu)
  obtain ⟨t,_,e⟩ := intermediate_value_Icc
    (show 0 + (n:ℝ) ≤ 0 + ((n+1:ℤ):ℝ) by push_cast; linarith)
    c.continuousOn (show x ∈ Icc _ _ from by
      rw [blend_shift p,blend_shift p]
      have l : (n:ℝ) ≤ x - blend u s 0 := Int.floor_le _
      have r : x - blend u s 0 < (n:ℝ) + 1 := Int.lt_floor_add_one _
      push_cast
      constructor <;> linarith)
  exact ⟨t,e⟩

/-- Interpolation of lifts descends to a continuous family on the curve.
In particular no continuity of the chosen section of the cover is needed. -/
theorem interpolate_lift (hf : Simple f) (inc : StrictMono u) (cu : Continuous u)
    (p : ∀ t, u (t+1) = u t + 1) :
    ∃ F : C(I × range f,range f), (∀ s, Bijective (fun z => F (s,z))) ∧
      (∀ z, F (0,z) = z) ∧
      ∀ t, F (1,rangeFactorization f t) = rangeFactorization f (u t) := by
  let q := rangeFactorization f
  have cq : Continuous q := hf.cover.continuous
  have sq : Surjective q := rangeFactorization_surjective
  choose a ha using (show ∀ z, ∃ x, q x = z from sq)
  let F (z : I × range f) := q (blend u z.1 (a z.2))
  have shift (x : ℝ) (n : ℤ) : q (x+n) = q x := by
    apply Subtype.ext
    change f (x+n) = f x
    simpa only [zsmul_eq_mul,mul_one] using hf.period.zsmul n x
  have eq (s : I) (x : ℝ) : F (s,q x) = q (blend u s x) := by
    obtain ⟨n,h⟩ := hf.inj _ _ (show f (a (q x)) = f x from congrArg Subtype.val (ha _))
    change q (blend u s (a (q x))) = _
    rw [h,blend_shift p,shift]
  have cf : Continuous F := by
    have quotient : IsQuotientMap (Prod.map (id : I → I) q) :=
      (IsOpenMap.id.prodMap hf.cover.isOpenMap).isQuotientMap (continuous_id.prodMap cq)
        (surjective_id.prodMap sq)
    apply quotient.continuous_iff.mpr
    rw [show F ∘ Prod.map (id : I → I) q =
      fun z => q (blend u z.1 z.2) from funext fun z => eq z.1 z.2]
    have c : Continuous (fun z : I × ℝ => (z.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact cq.comp (((continuous_const.sub c).mul continuous_snd).add
      (c.mul (cu.comp continuous_snd)))
  refine ⟨⟨F,cf⟩,?_,?_,?_⟩
  · intro s
    change Bijective (fun z => F (s,z))
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := sq x
      obtain ⟨y,rfl⟩ := sq y
      simp only [eq]
      intro h
      obtain ⟨n,b⟩ := hf.inj (blend u s x) (blend u s y) (congrArg Subtype.val h)
      rw [← blend_shift p] at b
      rw [(blend_mono inc s).injective b,shift]
    · intro x
      obtain ⟨x,rfl⟩ := sq x
      obtain ⟨t,rfl⟩ := blend_surj cu p s x
      exact ⟨q t,eq s t⟩
  · intro z
    obtain ⟨x,rfl⟩ := sq z
    exact (eq 0 x).trans (by simp [blend])
  · intro t
    exact (eq 1 t).trans (by simp [blend,q])

end Surface.Epstein
end
