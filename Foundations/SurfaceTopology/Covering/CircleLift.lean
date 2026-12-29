/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace.Components
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

/-! # Lifting a circle through a finite covering

The return times of a lifted angular parametrization form a nontrivial
subgroup of the integers. A generator gives an injective parametrization
of the component by a circle, regardless of its number of sheets.
-/
open Surface Thurston Function Topology Set Real
namespace Surface.Peripheral

variable {X : Type} [TopologicalSpace X] {p : X → Circle}

theorem return_period (cov : IsCoveringMap p) (f : C(ℝ, X))
    (lift : p ∘ f = Circle.exp) {s t : ℝ} (same : f s = f t) :
    ∃ m : ℤ, s = t + m * (2 * π) ∧ Periodic f (m * (2 * π)) := by
  have eq (r : ℝ) : p (f r) = Circle.exp r := congrFun lift r
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp ((eq s).symm.trans ((congrArg p same).trans (eq t)))
  refine ⟨m,hm,?_⟩
  have shifted : (fun r => f (r + m * (2 * π))) = f := by
    apply cov.eq_of_comp_eq (f.continuous.comp (continuous_id.add continuous_const)) f.continuous _ t
    · exact (congrArg f hm.symm).trans same
    · funext u
      exact (eq _).trans ((Circle.exp_eq_exp.mpr ⟨m,rfl⟩).trans (eq u).symm)
  exact fun r => congrFun shifted r

theorem return_generator (cov : IsCoveringMap p) (fin : (p ⁻¹' {1}).Finite)
    (f : C(ℝ, X)) (lift : p ∘ f = Circle.exp) :
    ∃ k : ℤ, k ≠ 0 ∧ Periodic f (k * (2 * π)) ∧
      ∀ m : ℤ, Periodic f (m * (2 * π)) → ∃ l : ℤ, m = l * k := by
  let H : AddSubgroup ℤ := {
    carrier := {k | Periodic f ((k:ℝ) * (2 * π))}
    zero_mem' := by simp [Periodic]
    add_mem' := by
      intro u v hu hv t
      change Periodic f ((u:ℝ) * (2 * π)) at hu
      change Periodic f ((v:ℝ) * (2 * π)) at hv
      rw [Int.cast_add, add_mul, ← add_assoc, hv _, hu _]
    neg_mem' := by
      intro u hu
      change Periodic f ((u:ℝ) * (2 * π)) at hu
      change Periodic f ((↑(-u) : ℝ) * (2 * π))
      rw [Int.cast_neg,neg_mul]
      exact hu.neg }
  obtain ⟨k,hk⟩ := IsAddCyclic.exists_zsmul_surjective (G := H)
  have gen (m : ℤ) (hm : Periodic f (m * (2 * π))) : ∃ l : ℤ, m = l * k.val := by
    obtain ⟨l,hl⟩ := hk ⟨m,hm⟩
    exact ⟨l,by simpa using (congrArg Subtype.val hl).symm⟩
  refine ⟨k.val,?_,k.property,gen⟩
  intro h
  let g : ℤ → ↥(p ⁻¹' {1}) := fun n =>
    ⟨f (n * (2 * π)), (congrFun lift _).trans (Circle.exp_int_mul_two_pi n)⟩
  let := fin.to_subtype
  obtain ⟨s,t,ne,b⟩ := Finite.exists_ne_map_eq_of_infinite g
  obtain ⟨m,eq,per⟩ := return_period cov f lift
    (show f (s * (2 * π)) = f (t * (2 * π)) from congrArg Subtype.val b)
  obtain ⟨l,rfl⟩ := gen m per
  simp only [h,mul_zero,Int.cast_zero,zero_mul,add_zero] at eq
  exact ne (Int.cast_injective (mul_right_cancel₀ two_pi_pos.ne' eq))

theorem finite_cover_circle [T2Space X] (cov : IsCoveringMap p) (fin : (p ⁻¹' {1}).Finite)
    {x : X} (px : p x = 1) : Nonempty (↥(connectedComponent x) ≃ₜ Circle) := by
  obtain ⟨f,⟨hx,lift⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ⟨Circle.exp,Circle.exp.continuous⟩ 0 x (px.trans Circle.exp_zero.symm)
  change p ∘ f = Circle.exp at lift
  obtain ⟨k,hk,per,gen⟩ := return_generator cov fin f lift
  have nz : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  let v (z : Circle) := f ((k:ℝ) * (z:ℂ).arg)
  have desc (t : ℝ) : v (Circle.exp t) = f ((k:ℝ) * t) := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
    unfold v
    rw [hm,show (k:ℝ) * (t + m * (2 * π)) =
        k*t + m • ((k:ℝ) * (2 * π)) by rw [zsmul_eq_mul]; ring]
    exact per.zsmul m _
  have cv : Continuous v := by
    apply (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective).continuous_iff.mpr
    rw [show v ∘ Circle.exp = fun t => f ((k:ℝ) * t) from funext desc]
    exact f.continuous.comp (continuous_const.mul continuous_id)
  have inj : Injective v := by
    intro a b h
    obtain ⟨m,hm,per'⟩ := return_period cov f lift
      (show f ((k:ℝ)*(a:ℂ).arg) = f ((k:ℝ)*(b:ℂ).arg) from h)
    obtain ⟨l,hl⟩ := gen m per'
    rw [hl,Int.cast_mul] at hm
    have eq : (a:ℂ).arg = (b:ℂ).arg + l * (2 * π) := by
      apply mul_left_cancel₀ nz
      linear_combination hm
    exact (Circle.exp_arg a).symm.trans ((Circle.exp_eq_exp.mpr ⟨l,eq⟩).trans (Circle.exp_arg b))
  have same : range v = range f := by
    refine Set.Subset.antisymm (fun _ ⟨z,e⟩ => ⟨_,e⟩) ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨Circle.exp (t / k),by rw [desc,mul_div_cancel₀ _ nz]⟩
  have loc : IsLocalHomeomorph (p ∘ f) := lift.symm ▸ Circle.isCoveringMap_exp.isLocalHomeomorph
  have op : IsOpen (range v) := by
    rw [same]
    exact (loc.of_comp cov.isLocalHomeomorph f.continuous).isOpenMap.isOpen_range
  have mem : x ∈ range v := by rw [same]; exact ⟨0,hx⟩
  have exactRange : range v = connectedComponent x :=
    Set.Subset.antisymm ((isPreconnected_range cv).subset_connectedComponent mem)
      (IsClopen.connectedComponent_subset ⟨(isCompact_range cv).isClosed,op⟩ mem)
  exact ⟨(Homeomorph.setCongr exactRange.symm).trans (cv.isClosedEmbedding inj).isEmbedding.toHomeomorph.symm⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- Every component over an embedded circle away from the postcritical
set is again an embedded circle, whether or not it is essential. -/
theorem circle_preimage (G : ThurstonMap S) {C E : Set S}
    (simple : Nonempty (C ≃ₜ Circle)) (dis : Disjoint C G.P)
    (he : ∃ z ∈ G.f ⁻¹' C, connectedComponentIn (G.f ⁻¹' C) z = E) :
    Nonempty (E ≃ₜ Circle) ∧ Disjoint E G.P := by
  let e := G.sphere.some.symm
  let := e.t2Space
  let := e.compactSpace
  obtain ⟨c⟩ := simple
  obtain ⟨x,hx,rfl⟩ := he
  let X := G.f ⁻¹' C
  let x' : X := ⟨x,hx⟩
  let y : C := ⟨G.f x,hx⟩
  let b := c.trans (Homeomorph.mulLeft (c y)⁻¹)
  let p := b ∘ C.restrictPreimage G.f
  have cov : IsCoveringMap p :=
    (G.covering_off_P.mono (show C ⊆ G.Pᶜ from Set.disjoint_left.mp dis)).isCoveringMap_restrictPreimage.homeomorph_comp b
  have px : p x' = 1 := inv_mul_cancel _
  have fin : (p ⁻¹' {1}).Finite := by
    refine ((G.fiber_finite (G.f x)).preimage
      (f := (Subtype.val : X → S)) Subtype.val_injective.injOn).subset ?_
    intro z hz
    exact congrArg Subtype.val (b.injective ((show p z = 1 from hz).trans px.symm))
  obtain ⟨d⟩ := finite_cover_circle cov fin px
  refine ⟨?_,Set.disjoint_left.mpr (fun z hz hp => Set.disjoint_left.mp dis
    (connectedComponentIn_subset (G.f ⁻¹' C) x hz) (G.mapsTo_P hp))⟩
  rw [connectedComponentIn_eq_image hx]
  exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x')).symm.trans d⟩

end Surface.Peripheral

