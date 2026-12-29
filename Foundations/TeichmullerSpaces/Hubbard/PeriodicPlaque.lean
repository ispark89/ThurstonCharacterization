/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ProngGraph

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
variable {D : Set ℂ} {f : ℂ → X}
theorem horizontal_translation (nf : NaturalDevelopment q D f)
    (od : IsOpen D) {x a b : ℝ} (ab : a < b)
    (seg : ∀ t ∈ Icc a b, xy t x ∈ D)
    (hit : f (xy a x) = f (xy b x)) :
    f =ᶠ[𝓝 (xy a x)] (f ∘ fun z => xy b x+(z-xy a x)) := by
  let z := fun t => xy t x
  obtain ⟨s,ss,ev⟩ := nf.match_germs nf od od (seg a ⟨le_rfl,ab.le⟩) (seg b ⟨ab.le,le_rfl⟩) hit
  rcases sq_eq_one_iff.mp ss with h|h
  · simpa only [h,one_mul] using ev
  · let τ := fun w : ℂ => z b+s*(w-z a)
    have action (t : ℝ) : τ (z t) = z (b-(t-a)) := by
      simp [τ,z,h,xy]
      ring
    let m := (a+b)/2
    have hm : m ∈ Icc a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
    have fix : τ (z m) = z m := by rw [action,show b-(m-a)=m by dsimp [m]; ring]
    let K := z '' Icc a b
    have hK : IsPreconnected K := isPreconnected_Icc.image z (by unfold z xy; fun_prop)
    have sub : K ⊆ D := image_subset_iff.mpr seg
    have map : MapsTo τ K D := by
      rintro _ ⟨t,ht,rfl⟩
      rw [action]
      exact seg _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have eq : f =ᶠ[𝓝 (z m)] (f ∘ τ) :=
      nf.propagate_affine_germ od ss ev hK (mem_image_of_mem z ⟨le_rfl,ab.le⟩) sub map
        (mem_image_of_mem z hm)
    obtain ⟨U,uo,mu,_,inj⟩ := nf.locally_injective q od (seg m hm)
    have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have near : ∀ᶠ w in 𝓝 (z m), w ∈ U ∧ τ w ∈ U :=
      (show ∀ᶠ w in 𝓝 (z m), w ∈ U from uo.mem_nhds mu).and
        (ct.continuousAt (uo.mem_nhds (by rw [fix]; exact mu)))
    obtain ⟨w,⟨hw,huw,htw⟩,hne⟩ := (((eq.and near).filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (z m) ≤ 𝓝 (z m))).and self_mem_nhdsWithin).exists
    have fixed : w = τ w := inj huw htw hw
    exfalso
    apply hne
    change w = z m
    simp only [τ,h] at fixed fix
    linear_combination (fixed+fix)/2

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem sat_run {U : Set X} (sat : HorizontalSaturated q U) (op : IsOpen D)
    (nf : NaturalDevelopment q D f) {y a b : ℝ} (ab : a ≤ b)
    (seg : ∀ t ∈ Icc a b, xy t y ∈ D) (ha : f (xy a y) ∈ U) : f (xy b y) ∈ U := by
  apply sat op nf (by simp [xy]) _ ha
  rintro z ⟨r,s,rp,sp,e,rfl⟩
  have low : a ≤ r*a+s*b := by linarith [congrArg (fun t : ℝ => t*a) e, mul_le_mul_of_nonneg_left ab sp]
  have high : r*a+s*b ≤ b := by linarith [congrArg (fun t : ℝ => t*b) e, mul_le_mul_of_nonneg_left ab rp]
  convert seg _ ⟨low,high⟩ using 1
  apply Complex.ext <;> simp [xy]
  rw [← add_mul,e,one_mul]

theorem compact_loop (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {y T : ℝ} (tp : 0 < T) (seg : ∀ t ∈ Icc 0 T, xy t y ∈ D)
    (hit : f (xy 0 y) = f (xy T y)) :
    IsCompact (horizontalLeaf q (f (xy 0 y))) := by
  let z := fun t => xy t y
  let B := (f ∘ z) '' Icc 0 T
  have ct : Continuous z := by unfold z xy; fun_prop
  have kc : IsCompact B := isCompact_Icc.image_of_continuousOn
    (nf.hol.continuousOn.comp ct.continuousOn seg)
  have shift := ct.continuousAt.eventually (horizontal_translation nf op tp seg hit)
  have loc (u : ℝ) (hu : u ∈ Ico 0 T) : ∀ᶠ t in 𝓝 u, f (z t) ∈ B := by
    rcases hu.1.eq_or_lt with e|e
    · subst u
      filter_upwards [shift,gt_mem_nhds tp,lt_mem_nhds (neg_lt_zero.mpr tp)] with t ht h1 h2
      rcases le_total 0 t with h|h
      · exact ⟨t,⟨h,h1.le⟩,rfl⟩
      refine ⟨T+t,⟨by linarith,by linarith⟩,?_⟩
      change f (z (T+t)) = f (z t)
      rw [ht,Function.comp_apply]
      congr 1
      simp [z,xy]; ring
    filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Ioo 0 T from ⟨e,hu.2⟩)] with t ht
    exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩
  have sat : HorizontalSaturated q B := by
    intro E g oe ng v w eq s hv
    have im (u : ℂ) (h : u ∈ segment ℝ v w) : u.im = v.im := by
      obtain ⟨r,t,_,_,e,rfl⟩ := h
      simp [← eq]; rw [← add_mul,e,one_mul]
    have near (u : ℂ) (h : u ∈ segment ℝ v w) :
        ∀ᶠ a in 𝓝[segment ℝ v w] u, g u ∈ B ↔ g a ∈ B := by
      by_cases b : g u ∈ B
      case neg =>
        have c := ng.hol.continuousOn.continuousAt (oe.mem_nhds (s h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (c (kc.isClosed.isOpen_compl.mem_nhds b))] with a ha
        exact iff_of_false b ha
      obtain ⟨t,ht,e⟩ : ∃ t ∈ Ico 0 T, g u = f (z t) := by
        obtain ⟨t,ht,e⟩ := b
        rcases ht.2.eq_or_lt with rfl|lt
        · exact ⟨0,⟨le_rfl,tp⟩,e.symm.trans hit.symm⟩
        exact ⟨t,⟨ht.1,lt⟩,e.symm⟩
      obtain ⟨d,ds,de⟩ := ng.match_germs nf oe op (s h) (seg _ ⟨ht.1,ht.2.le⟩) e
      let τ := fun a : ℂ => z t + d*(a-u)
      have c : Continuous (fun a => (τ a).re) := by unfold τ; fun_prop
      have l : ∀ᶠ a in 𝓝 u, f (z (τ a).re) ∈ B := by
        have td : Tendsto (fun a => (τ a).re) (𝓝 u) (𝓝 t) := by simpa [τ,z,xy] using (c.continuousAt (x := u)).tendsto
        exact td.eventually (loc t ht)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (l.and de)] with a ha hl
      refine iff_of_true b ?_
      have same : z (τ a).re = τ a := by
        apply Complex.ext
        · simp [z,xy]
        rcases sq_eq_one_iff.mp ds with rfl|rfl <;> simp [z,xy,τ,im a ha,im u h]
      rw [hl.2,Function.comp_apply]
      change f (τ a) ∈ B
      rw [← same]; exact hl.1
    exact ((convex_segment v w).isPreconnected.induction₂ (fun x y => g x ∈ B ↔ g y ∈ B)
      near (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (left_mem_segment ℝ v w) (right_mem_segment ℝ v w)).mp hv
  have eq : horizontalLeaf q (f (xy 0 y)) = B := by
    refine subset_antisymm (fun x hx => hx _ sat ⟨0,⟨le_rfl,tp.le⟩,rfl⟩) ?_
    rintro _ ⟨u,hu,rfl⟩
    exact sat_run (leaf_sat _) op nf hu.1 (fun t ht => seg t ⟨ht.1,ht.2.trans hu.2⟩) (leaf_self _ _)
  rwa [eq]

end Teichmuller.Hubbard
