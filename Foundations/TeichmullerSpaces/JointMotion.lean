/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MotionContinuity
public import TeichmullerSpace.Quadratic
public import TeichmullerSpace.Automorphism

@[expose] public section
/-! # Joint continuity of holomorphic motions of the sphere

Three auxiliary labels disjoint from a test point are sent to infinity,
zero and one. This reduces the unnormalized motion to the omitted-values
criterion, with the labels chosen separately at each test point.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Thurston.Sphere Manifold OnePoint
noncomputable section
namespace Surface.Motion

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] {z : E} {x : X} {a : E → X ≃ₜ Y}

theorem coe_south {y : Y} (h : y ≠ ∞) : (south y : Y) = y := by
  obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
  simp

theorem dsouth {f : E → Y} (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f z)
    (h : f z ≠ ∞) : DifferentiableAt ℂ (fun t => south (f t)) z := by
  apply mdifferentiableAt_iff_differentiableAt.mp
  have d := mdifferentiable_chart (I := 𝓘(ℂ)) ((0:ℂ):Y)
  rw [chart_coe] at d
  exact (d.mdifferentiableAt (show f z ∈ south.source by rwa [south_source])).comp _ hf

theorem dcoe {f : E → ℂ} (hf : DifferentiableAt ℂ f z) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun t => (f t : Y)) z := by
  have d := mdifferentiable_chart (I := 𝓘(ℂ)) ((0:ℂ):Y)
  rw [chart_coe] at d
  have mem : f z ∈ south.target := by
    simpa using south.map_source (show (f z : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
  exact (d.mdifferentiableAt_symm mem).comp _ (mdifferentiableAt_iff_differentiableAt.mpr hf)

/-- Place one moving finite pole at infinity. -/
def place (c : ℂ) : Y ≃ₜ Y := (Quadratic.shift (-c)).trans inversion

theorem place_pole (c : ℂ) : place c (c : Y) = ∞ := by
  change fromNorth (c + -c) = ∞
  simp [fromNorth]

theorem place_ne {c : ℂ} {y : Y} (ne : y ≠ (c : Y)) : place c y ≠ ∞ :=
  fun e => ne ((place c).injective (e.trans (place_pole c).symm))

def toAffine (c : ℂ) (y : Y) := south (place c y)

theorem aff_inf (c : ℂ) : toAffine c ∞ = 0 := south_coe 0

theorem aff_coe {c w : ℂ} (h : w ≠ c) : toAffine c (w : Y) = (w - c)⁻¹ := by
  change south (fromNorth (w + -c)) = _
  rw [← sub_eq_add_neg, fromNorth, ite_eq_right (sub_ne_zero.mpr h), south_coe]

theorem aff_north {c : ℂ} {y : Y} (h : y ≠ ((0:ℂ):Y)) (ne : y ≠ (c : Y)) :
    toAffine c y = north y / (1 - c * north y) := by
  induction y using OnePoint.rec with
  | infty => simp [aff_inf]
  | coe w =>
    have n : w ≠ 0 := fun e => h (congrArg OnePoint.some e)
    have m : w ≠ c := fun e => ne (congrArg OnePoint.some e)
    rw [aff_coe m, north_coe, ← div_eq_mul_inv, ← div_self n, ← sub_div, div_div_eq_mul_div,
      inv_mul_cancel₀ n, one_div]

theorem daff {f : E → Y} {c : E → ℂ} (dc : DifferentiableAt ℂ c z)
    (df : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f z) (ne : f z ≠ (c z : Y)) :
    DifferentiableAt ℂ (fun t => toAffine (c t) (f t)) z := by
  have ev : ∀ᶠ t in 𝓝 z, f t ≠ (c t : Y) :=
    (df.continuousAt.prodMk_nhds (dcoe dc).continuousAt) (isClosed_diagonal.isOpen_compl.mem_nhds ne)
  by_cases hi : f z = ∞
  · have d := mdifferentiable_chart (I := 𝓘(ℂ)) (∞ : Y)
    rw [chart_infty] at d
    have mem : f z ∈ north.source := hi ▸ OnePoint.infty_ne_coe _
    have dn : DifferentiableAt ℂ (fun t => north (f t)) z :=
      mdifferentiableAt_iff_differentiableAt.mp ((d.mdifferentiableAt mem).comp _ df)
    have dd : DifferentiableAt ℂ (fun t => 1 - c t * north (f t)) z :=
      (differentiableAt_const (1:ℂ)).sub (dc.mul dn)
    have nn :
      (fun t => (1:ℂ) - c t * north (f t)) z ≠ 0 := by simp [hi]
    apply (dn.mul (dd.inv nn)).congr_of_eventuallyEq
    filter_upwards [ev,df.continuousAt.eventually_ne (show f z ≠ ((0:ℂ):Y) by rw [hi]; simp)]
      with t et nz
    exact (aff_north nz et).trans (div_eq_mul_inv _ _)
  · have n : south (f z) ≠ c z := fun e => ne ((coe_south hi).symm.trans
      (congrArg OnePoint.some e))
    apply (((dsouth df hi).sub dc).inv (sub_ne_zero.mpr n)).congr_of_eventuallyEq
    filter_upwards [ev,df.continuousAt.eventually_ne hi] with t et ht
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp ht
    change toAffine (c t) (f t) = (south (f t) - c t)⁻¹
    rw [← hw,south_coe]
    exact aff_coe (fun e => et (hw.symm.trans (congrArg OnePoint.some e)))


theorem aff_inj {c : ℂ} {y y' : Y} (ne : y ≠ (c : Y)) (ne' : y' ≠ (c : Y))
    (e : toAffine c y = toAffine c y') : y = y' :=
  (place c).injective (((coe_south (place_ne ne)).symm.trans (congrArg OnePoint.some e)).trans
    (coe_south (place_ne ne')))

/-- A holomorphic family of affine coordinates, injective off a common
point, can be normalized at two further labels. -/
theorem affine_joint [T1Space X] {A B C : X} (ba : B ≠ A) (ca : C ≠ A) (cb : C ≠ B)
    (xa : x ≠ A) (xb : x ≠ B) (xc : x ≠ C)
    {u : E → X → ℂ} (base : ContinuousAt (u z) x)
    (ev : ∀ᶠ t in 𝓝 z, InjOn (u t) {A}ᶜ ∧ ∀ y, DifferentiableAt ℂ (fun w => u w y) t) :
    ContinuousAt (fun p : E × X => u p.1 p.2) (z,x) := by
  let P : Set Y := {∞, ((0:ℂ):Y), ((1:ℂ):Y)}
  have fin : P.Finite := by simp [P]
  have hp : 3 ≤ P.ncard := by
    simp [P, Set.ncard_insert_of_notMem]
  let v (t : E) := u t C - u t B
  let f (t : E) (y : X) : Y := ↑((u t y - u t B) * (v t)⁻¹)
  have b : ContinuousAt (f z) x :=
    OnePoint.continuous_coe.continuousAt.comp ((base.sub continuousAt_const).mul continuousAt_const)
  have n {t} (h : InjOn (u t) {A}ᶜ) : v t ≠ 0 := sub_ne_zero.mpr (fun e => cb (h ca ba e))
  have hol : ∀ᶠ t in 𝓝 z, ∀ y, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => f w y) t := by
    filter_upwards [ev] with t ht
    intro y
    have dv : DifferentiableAt ℂ v t := (ht.2 C).sub (ht.2 B)
    exact dcoe (((ht.2 y).sub (ht.2 B)).mul (dv.inv (n ht.1)))
  have ne : ∀ᶠ y in 𝓝 x, y ≠ A ∧ y ≠ B ∧ y ≠ C :=
    (continuousAt_id.eventually_ne xa).and
      ((continuousAt_id.eventually_ne xb).and (continuousAt_id.eventually_ne xc))
  have avoid : ∀ᶠ p in 𝓝 (z,x), f p.1 p.2 ∉ P := by
    filter_upwards [ev.prodMk_nhds ne] with p h
    have n0 : u p.1 p.2 - u p.1 B ≠ 0 :=
      sub_ne_zero.mpr fun e => h.2.2.1 (h.1.1 h.2.1 ba e)
    have n1 : u p.1 p.2 - u p.1 B ≠ v p.1 :=
      fun e => h.2.2.2 (h.1.1 h.2.1 ca (sub_left_inj.mp e))
    change ↑((u p.1 p.2 - u p.1 B) * (v p.1)⁻¹) ∉ P
    simp [P, ← div_eq_mul_inv, div_eq_one_iff_eq (n h.1.1), n1, n0, n h.1.1]
  have h := normal_continuous fin hp b hol avoid
  have hs : ContinuousAt (fun p : E × X => south (f p.1 p.2)) (z,x) :=
    (south.continuousAt (show f z x ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)).comp (f := fun p : E × X => f p.1 p.2) h
  have hu (y : X) : ContinuousAt (fun p : E × X => u p.1 y) (z,x) :=
    (ev.self_of_nhds.2 y).continuousAt.comp (f := Prod.fst) (g := fun w => u w y) (x := (z,x)) continuous_fst.continuousAt
  apply ((hs.mul ((hu C).sub (hu B))).add (hu B)).congr
  filter_upwards [continuous_fst.continuousAt.eventually ev] with p ht
  change south (f p.1 p.2) * v p.1 + u p.1 B = u p.1 p.2
  simp [f, n ht.1]


theorem joint_finite [T1Space X]
    (h : ∀ᶠ t in 𝓝 z, ∀ y, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => a w y) t)
    (hx : a z x ≠ ∞) :
    ContinuousAt (fun p : E × X => a p.1 p.2) (z,x) := by
  let : Infinite X := Infinite.of_injective (fun w : ℂ => (a z).symm (w : Y))
    ((a z).symm.injective.comp OnePoint.coe_injective)
  obtain ⟨A,hA⟩ := ((finite_singleton ((a z).symm ∞)).insert x).exists_notMem
  obtain ⟨B,hB⟩ := ((finite_singleton A).insert x).exists_notMem
  obtain ⟨C,hC⟩ := (((finite_singleton B).insert A).insert x).exists_notMem
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hA hB hC
  have ae : a z A ≠ ∞ := fun e => hA.2 ((a z).eq_symm_apply.mpr e)
  let c (t : E) := south (a t A)
  let u (t : E) (y : X) := toAffine (c t) (a t y)
  have away {t : E} (ha : a t A ≠ ∞) {y : X} (hy : y ≠ A) :
      a t y ≠ (c t : Y) :=
    fun e => hy ((a t).injective (e.trans (coe_south ha)))
  have mem : place (c z) (a z x) ∈ south.source := by
    rw [south_source]
    exact place_ne (away ae (Ne.symm hA.1))
  have base : ContinuousAt (u z) x :=
    (south.continuousAt mem).comp (f := fun y => place (c z) (a z y)) ((place (c z)).continuous.comp (a z).continuous).continuousAt
  have near : ∀ᶠ t in 𝓝 z, a t A ≠ ∞ := (h.self_of_nhds A).continuousAt.eventually_ne ae
  have ev : ∀ᶠ t in 𝓝 z, InjOn (u t) {A}ᶜ ∧ ∀ y, DifferentiableAt ℂ (fun w => u w y) t := by
    filter_upwards [h,eventually_eventually_nhds.mpr near] with t ht nt
    have ta := nt.self_of_nhds
    refine ⟨fun _ hy _ hy' e => (a t).injective (aff_inj (away ta hy) (away ta hy') e), ?_⟩
    intro y
    by_cases e : y = A
    · subst y
      apply (differentiableAt_const (south ∞)).congr_of_eventuallyEq
      filter_upwards [nt] with s hs
      have hm : place (c s) (a s A) = ∞ :=
        (congrArg (place (c s)) (coe_south hs).symm).trans (place_pole _)
      exact congrArg south hm
    exact daff (dsouth (ht A) ta) (ht y) (away ta e)
  have hu := affine_joint hB.2 hC.2.1 hC.2.2 (Ne.symm hA.1) (Ne.symm hB.1) (Ne.symm hC.1) base ev
  have nz : u z x ≠ 0 := by
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hx
    have wn : w ≠ c z := fun e => away ae (Ne.symm hA.1) (hw.symm.trans (congrArg OnePoint.some e))
    change toAffine (c z) (a z x) ≠ 0
    rw [← hw, aff_coe wn]
    exact inv_ne_zero (sub_ne_zero.mpr wn)
  have hc : ContinuousAt (fun p : E × X => c p.1) (z,x) :=
    (dsouth (h.self_of_nhds A) ae).continuousAt.comp (g := c) (x := (z,x))
      continuous_fst.continuousAt
  apply (OnePoint.continuous_coe.continuousAt.comp ((hu.inv₀ nz).add hc)).congr
  filter_upwards [hu.eventually_ne nz,near.prodMk_nhds
    (continuousAt_id.eventually_ne (Ne.symm hA.1))] with p hn hp
  have ne := away hp.1 (y := p.2) hp.2
  have ny : a p.1 p.2 ≠ ∞ := by
    intro e
    apply hn
    change toAffine (c p.1) (a p.1 p.2) = 0
    rw [e,aff_inf]
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp ny
  have wn : w ≠ c p.1 := fun e => ne (hw.symm.trans (congrArg OnePoint.some e))
  change ((toAffine (c p.1) (a p.1 p.2))⁻¹ + c p.1 : ℂ) = (a p.1 p.2 : Y)
  rw [← hw,aff_coe wn,inv_inv,sub_add_cancel]

/-- Joint continuity of a sphere motion follows from holomorphicity at
each label on a common parameter neighborhood. -/
theorem joint_sphere [T1Space X]
    (h : ∀ᶠ t in 𝓝 z, ∀ y, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => a w y) t)
    (x : X) : ContinuousAt (fun p : E × X => a p.1 p.2) (z,x) := by
  by_cases hi : a z x = ∞
  · let b (t : E) := (a t).trans inversion
    have d : ∀ᶠ t in 𝓝 z, ∀ y, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun w => b w y) t := by
      filter_upwards [h] with t ht
      exact fun y => (inversion_rational.mdifferentiable _).comp _ (ht y)
    have bx : b z x ≠ ∞ := by
      change inversion (a z x) ≠ ∞
      rw [hi]
      exact OnePoint.coe_ne_infty (0:ℂ)
    apply (inversion.symm.continuous.continuousAt.comp (joint_finite d bx)).congr
    exact Eventually.of_forall fun p => inversion.symm_apply_apply (a p.1 p.2)
  exact joint_finite h hi

end Surface.Motion
end
