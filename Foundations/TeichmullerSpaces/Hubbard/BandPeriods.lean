/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}

namespace Band

/-- On an open convex developing domain every collision acts by a translation
throughout the overlap. A half-turn is excluded by its interior fixed point. -/
theorem shift (op : IsOpen D) (cv : Convex ℝ D) (nf : NaturalDevelopment q D f)
    {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) (e : f u = f v)
    {z : ℂ} (hz : z ∈ D) (hz' : z + (v-u) ∈ D) : f (z + (v-u)) = f z := by
  obtain ⟨s,ss,ev⟩ := nf.match_germs nf op op hu hv e
  let τ := fun w : ℂ => v+s*(w-u)
  have prop (p : ℂ) (hp : p ∈ D) (pt : τ p ∈ D) : f =ᶠ[𝓝 p] (f ∘ τ) := by
    have maps : MapsTo τ (segment ℝ u p) D := by
      rintro w ⟨a,b,ha,hb,ab,rfl⟩
      convert cv hv pt ha hb ab using 1
      simp only [τ,real_smul]
      have ce : (a:ℂ)+b=1 := by exact_mod_cast ab
      linear_combination (s*u-v)*ce
    exact nf.propagate_affine_germ op ss ev (convex_segment u p).isPreconnected
      (left_mem_segment ℝ _ _) (cv.segment_subset hu hp) maps (right_mem_segment ℝ _ _)
  rcases sq_eq_one_iff.mp ss with h|h
  · have eq : τ z = z+(v-u) := by simp only [τ,h]; ring
    rw [← eq]
    exact (prop z hz (eq.symm ▸ hz')).eq_of_nhds.symm
  let m := (u+v)/2
  have hm : m ∈ D := by
    convert cv hu hv (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num) using 1
    simp [real_smul,m]; ring
  have fix : τ m = m := by simp only [τ,m,h]; ring
  have eq := prop m hm (fix.symm ▸ hm)
  obtain ⟨U,uo,mu,_,inj⟩ := nf.locally_injective q op hm
  have ct : Continuous τ := by unfold τ; fun_prop
  have near : ∀ᶠ w in 𝓝 m, w ∈ U ∧ τ w ∈ U :=
    (uo.eventually_mem mu).and (ct.continuousAt (uo.mem_nhds (by rw [fix]; exact mu)))
  obtain ⟨w,⟨hw,huw,htw⟩,hne⟩ := (((eq.and near).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] m ≤ 𝓝 m)).and self_mem_nhdsWithin).exists
  have fixed : w = τ w := inj huw htw hw
  exfalso
  apply hne
  change w = m
  simp only [τ,h] at fixed fix
  linear_combination (fixed+fix)/2

theorem reduce (x : ℝ) {c : ℝ} (cp : 0 < c) :
    ∃ n : ℤ, x - (n:ℝ)*c ∈ Ico 0 c := by
  use ⌊x / c⌋
  have a := (le_div_iff₀ cp).mp (Int.floor_le (x / c))
  have b := (div_lt_iff₀ cp).mp (Int.lt_floor_add_one (x / c))
  constructor <;> linarith

omit [T2Space X] in
theorem finite_fibre (o : IsOpen D) (nf : NaturalDevelopment q D f) (p : X)
    {K : Set ℂ} (kc : IsCompact K) (sub : K ⊆ D) : (K ∩ f ⁻¹' {p}).Finite := by
  refine kc.induction_on (p := fun S => (S ∩ f ⁻¹' {p}).Finite) (by simp)
    (fun _ _ h t => t.subset (inter_subset_inter_left _ h)) ?_ ?_
  · intro A B a b
    rw [union_inter_distrib_right]; exact a.union b
  intro z hz
  obtain ⟨U,uo,zu,_,inj⟩ := nf.locally_injective q o (sub hz)
  refine ⟨U,mem_nhdsWithin_of_mem_nhds (uo.mem_nhds zu),Set.Subsingleton.finite ?_⟩
  rintro w ⟨wu,wp⟩ v ⟨vu,vp⟩
  exact inj wu vu ((mem_singleton_iff.mp wp).trans (mem_singleton_iff.mp vp).symm)

variable {A : Set ℝ} {c : ℝ}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem real_shift (per : ∀ z : ℂ, z.im ∈ A → f (z+c) = f z) (z : ℂ) (hz : z.im ∈ A)
    (k : ℤ) : f (z-(k:ℂ)*c) = f z := by
  have p : Function.Periodic (fun t : ℝ => f (z+t)) c := by
    intro t
    simpa [add_assoc] using per (z+t) (by simpa using hz)
  simpa [zsmul_eq_mul,sub_eq_add_neg] using p.sub_zsmul_eq (x := 0) k

theorem least_period (o : IsOpen A) (cv : Convex ℝ A) (zero : (0:ℝ) ∈ A)
    (nf : NaturalDevelopment q (im ⁻¹' A) f) (tp : 0 < T) (hit : f 0 = f (T:ℂ)) :
    ∃ c > (0:ℝ), (∀ z : ℂ, z.im ∈ A → f (z+c) = f z) ∧
      ∀ u : ℂ, u.im ∈ A → ∀ v : ℂ, v.im = u.im → f u = f v →
        ∃ k : ℤ, v = u + (k:ℂ)*c := by
  have op := o.preimage continuous_im
  have cd : Convex ℝ (im ⁻¹' A) := cv.linear_preimage imLm
  have d0 : (0:ℂ) ∈ im ⁻¹' A := zero
  obtain ⟨U,uo,zu,_,inj⟩ := nf.locally_injective q op d0
  have tr : ∀ᶠ z in 𝓝 (xy 0 0), f z ∈ ({f 0} : Set X) → z.re = 0 := by
    rw [show xy 0 0 = 0 by simp [xy]]
    filter_upwards [uo.mem_nhds zu] with z hz e
    rw [inj hz zu (mem_singleton_iff.mp e)]; rfl
  obtain ⟨c,cp,_,_,back,miss⟩ := first_return_of_hit nf isClosed_singleton tp
    (fun t _ => show (xy t 0).im ∈ A by simpa [xy] using zero)
    (by simp [xy]) tr (by simpa [xy] using hit.symm)
  have endp : f 0 = f (c:ℂ) := by simpa [xy] using (mem_singleton_iff.mp back).symm
  have per (z : ℂ) (hz : z.im ∈ A) : f (z+c) = f z := by
    simpa using shift op cd nf d0 (show (c:ℂ).im ∈ A by simpa using zero) endp hz
      (show (z+(c-0:ℂ)).im ∈ A by simpa using hz)
  refine ⟨c,cp,per,?_⟩
  intro u hu v ev e
  have h : f (v-u) = f 0 := by
    simpa using shift op cd nf (u := u) (v := v) hu (show v.im ∈ A by rw [ev]; exact hu) e d0
      (show ((0:ℂ)+(v-u)).im ∈ A by simpa [ev] using zero)
  obtain ⟨k,hk⟩ := reduce (v-u).re cp
  let r := (v-u).re - (k:ℝ)*c
  have e' : v-u-(k:ℂ)*c = (r:ℂ) := by
    apply Complex.ext <;> simp [r,ev]
  have er : f (r:ℂ) = f 0 := by
    rw [← e',real_shift per (v-u) (by simpa [ev] using zero),h]
  have zr : r = 0 := by
    by_contra bad
    exact miss r ⟨lt_of_le_of_ne hk.1 (Ne.symm bad),hk.2⟩ (by simpa [xy] using er)
  rw [zr,ofReal_zero] at e'
  exact ⟨k,by linear_combination e'⟩

end Band
end Teichmuller.Hubbard
