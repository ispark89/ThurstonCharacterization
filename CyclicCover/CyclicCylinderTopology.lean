/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.CyclicTopology
@[expose] public section
open Set Function Topology
noncomputable section
namespace Surface.Curves
variable {T : Type} [TopologicalSpace T]

/-- A global translation chart descends to a cylinder chart, with the
angular and height coordinates prescribed on every orbit. -/
theorem deckOrbit_cylinder (d : T ≃ₜ T) (e : T ≃ₜ ℝ × ℝ)
    (step : ∀ x, e (d x) = ((e x).1 + 2 * Real.pi, (e x).2)) :
    ∃ H : Quotient (deckOrbitRel d) ≃ₜ Circle × ℝ,
      ∀ x, H (deckOrbitMap d x) = (Circle.exp (e x).1, (e x).2) := by
  have iter (n : ℤ) (x : T) :
      e ((d^n) x) = ((e x).1 + n * (2 * Real.pi), (e x).2) := by
    induction n using Int.induction_on generalizing x with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one,Homeomorph.mul_apply,ih,step]
      push_cast
      apply Prod.ext <;> simp ; ring
    | pred n ih =>
      have h := step (d⁻¹ x)
      rw [Homeomorph.inv_apply,d.apply_symm_apply] at h
      have a : (e x).1 = (e (d.symm x)).1 + 2 * Real.pi := congrArg Prod.fst h
      have b : (e x).2 = (e (d.symm x)).2 := by have hh := congrArg Prod.snd h; exact hh
      rw [zpow_sub_one,Homeomorph.mul_apply,ih,Homeomorph.inv_apply,a,b]
      push_cast
      apply Prod.ext <;> simp ; ring
  let F : T → Circle × ℝ := Prod.map Circle.exp id ∘ e
  have cf : Continuous F := (Circle.exp.continuous.prodMap continuous_id).comp e.continuous
  have op : IsOpenMap F := (Circle.isCoveringMap_exp.isOpenMap.prodMap (Homeomorph.refl ℝ).isOpenMap).comp e.isOpenMap
  have fibers (x y : T) : F x = F y ↔ (deckOrbitRel d).r x y := by
    constructor
    · intro h
      obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (show Circle.exp (e y).1 = Circle.exp (e x).1 from congrArg Prod.fst h.symm)
      refine ⟨n,e.injective ?_⟩
      rw [iter]
      exact Prod.ext hn.symm (by have hh := congrArg Prod.snd h; exact hh)
    · rintro ⟨n,rfl⟩
      symm
      apply Prod.ext
      · apply Circle.exp_eq_exp.mpr
        exact ⟨n,by change (e ((d^n) x)).1 = (e x).1 + _; rw [iter]⟩
      · have hh := congrArg Prod.snd (iter n x); exact hh
  let q : Quotient (deckOrbitRel d) → Circle × ℝ :=
    Quotient.lift F (fun x y h => (fibers x y).mpr h)
  have bij : Bijective q := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      exact fun h => Quotient.sound ((fibers x y).mp h)
    · rintro ⟨z,t⟩
      obtain ⟨s,hs⟩ := Circle.exp_surjective z
      exact ⟨deckOrbitMap d (e.symm (s,t)),by
        change F (e.symm (s,t)) = _
        simp [F,hs]⟩
  have cq : Continuous q := isQuotientMap_quotient_mk'.continuous_iff.mpr cf
  have oq : IsOpenMap q := by
    intro U hu
    have eq : q '' U = F '' (deckOrbitMap d ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨x,rfl⟩ := Quotient.exists_rep a
        exact ⟨x,ha,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨_,hx,rfl⟩
    rw [eq]
    exact op _ (hu.preimage continuous_quotient_mk')
  let E := Equiv.ofBijective q bij
  have ci : Continuous E.symm := continuous_def.mpr (fun U hu => by
    rw [← E.image_eq_preimage_symm]; exact oq U hu)
  exact ⟨⟨E,cq,ci⟩,fun x => rfl⟩

/-- A generator preserving horizontal lines may have a different nonzero
translation length on every line. Normalize the length using continuity
of the generator on the vertical transversal. -/
theorem deckOrbit_cylinder_of_line_translations (d : T ≃ₜ T)
    (e : T ≃ₜ ℝ × ℝ) (free : ∀ x, d x ≠ x)
    (height : ∀ x, (e (d x)).2 = (e x).2)
    (parallel : ∀ x y, (e x).2 = (e y).2 →
      (e (d x)).1 - (e x).1 = (e (d y)).1 - (e y).1) :
    ∃ H : Quotient (deckOrbitRel d) ≃ₜ Circle × ℝ,
      ∀ x, (H (deckOrbitMap d x)).2 = (e x).2 := by
  let a : ℝ → ℝ := fun t => (e (d (e.symm (0,t)))).1
  have ca : Continuous a := by unfold a; fun_prop
  have nz (t : ℝ) : a t ≠ 0 := by
    intro h
    apply free (e.symm (0,t))
    apply e.injective
    apply Prod.ext
    · simpa only [e.apply_symm_apply] using
        (show (e (d (e.symm (0,t)))).1 = (e (e.symm (0,t))).1 by
          rw [e.apply_symm_apply]; exact h)
    · exact height _
  have move (x : T) : (e (d x)).1 = (e x).1 + a (e x).2 := by
    have h := parallel x (e.symm (0,(e x).2)) (by simp)
    rw [e.apply_symm_apply] at h
    change (e (d x)).1 - (e x).1 = a (e x).2 - 0 at h
    linarith
  have hp : 2 * Real.pi ≠ 0 := by positivity
  let r : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (p.1 * (2 * Real.pi) / a p.2,p.2)
      invFun := fun p => (p.1 * a p.2 / (2 * Real.pi),p.2)
      left_inv := by
        intro p
        apply Prod.ext
        · dsimp; field_simp [nz p.2,Real.pi_ne_zero]
        · rfl
      right_inv := by
        intro p
        apply Prod.ext
        · dsimp; field_simp [nz p.2,Real.pi_ne_zero]
        · rfl
      continuous_toFun := by fun_prop (disch := exact fun p => nz p.2)
      continuous_invFun := by fun_prop (disch := exact hp) }
  have step (x : T) : (e.trans r) (d x) =
      (((e.trans r) x).1 + 2 * Real.pi, ((e.trans r) x).2) := by
    apply Prod.ext
    · change (e (d x)).1 * (2 * Real.pi) / a (e (d x)).2 =
        (e x).1 * (2 * Real.pi) / a (e x).2 + 2 * Real.pi
      rw [height,move]
      field_simp [nz (e x).2]
    · exact height x
  obtain ⟨H,h⟩ := deckOrbit_cylinder d (e.trans r) step
  exact ⟨H,fun x => by rw [h x]; rfl⟩
end Surface.Curves
end
#print axioms Surface.Curves.deckOrbit_cylinder
#print axioms Surface.Curves.deckOrbit_cylinder_of_line_translations
