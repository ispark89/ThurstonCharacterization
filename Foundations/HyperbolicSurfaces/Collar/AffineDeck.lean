/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.CollarCuts

@[expose] public section
/-! # Affine normal form for disk deck transformations

The half trace bound gives a boundary fixed point. A rotation taking
1 to that point, composed with the Cayley map, conjugates the action
to a real affine map of the upper half-plane with positive slope. -/
open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Collar.Holonomy
open Complex U Polar

private theorem align {z d : ℂ} (h : normSq z = normSq d) :
    ∃ k : ℂ, normSq k = 1 ∧ z = k*d := by
  by_cases nz : d = 0
  · rw [nz,map_zero] at h
    exact ⟨1,by simp,by simp [nz,normSq_eq_zero.mp h]⟩
  exact ⟨z/d,by rw [normSq_div,h,div_self (normSq_pos.mpr nz).ne'],(div_mul_cancel₀ _ nz).symm⟩

theorem normal {m : U} (v : m.valid) (tr : 1 ≤ |m.tr|) :
    ∃ (k : ℂ) (a b : ℝ), normSq k = 1 ∧ 0 < a ∧
      ∀ z ∈ halfPlane, m.act (k * cay I z) = k * cay I ((a:ℂ)*z+b) := by
  let t := m.a.re
  let y := m.a.im
  let r := Real.sqrt (t^2-1)
  have sq : r^2 = t^2-1 := by
    apply Real.sq_sqrt
    change 1 ≤ |t| at tr
    nlinarith [sq_abs t]
  have prod : (t+r)*(t-r) = 1 := by linarith
  have nz := right_ne_zero_of_mul_eq_one prod
  have eq : normSq m.b = normSq ((r:ℂ)-I*y) := by
    have q : t*t+y*y - normSq m.b = 1 := v
    simp only [normSq_apply,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,
      mul_zero,zero_mul,sub_zero,zero_add,one_mul,zero_sub,neg_mul_neg]
    rw [normSq_apply] at q
    linarith
  obtain ⟨k,hk,kb⟩ := align eq
  let a := (t+r)/(t-r)
  let b := 2*y/(t-r)
  have ha : 0 < a := by
    rw [show a = 1 / ((t-r)^2) by unfold a;field_simp;linarith]
    positivity
  refine ⟨k,a,b,hk,ha,fun z hz => ?_⟩
  have hi : 0 < I.im := by simp
  have hx : k * cay I z ∈ disk := by
    rw [inside,map_mul,hk,one_mul]
    exact cay_disk hi hz
  let w : ℂ := (a:ℂ)*z+b
  have hw : 0 < w.im := by
    change 0 < z.im at hz
    simp only [w,add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_pos ha hz
  have wz : ((t:ℂ)-r)*w = ((t:ℂ)+r)*z + 2*y := by
    unfold w a b
    push_cast
    have nc : (t:ℂ)-r ≠ 0 := by exact_mod_cast nz
    field_simp
  have ka : m.a = (t:ℂ)+I*y := by
    apply Complex.ext <;> simp [t,y]
  have kk : conj k * k = 1 := by rw [mul_comm,mul_conj,hk,ofReal_one]
  change m.act (k * cay I z) = k * cay I w
  conv => rhs; unfold cay
  rw [act,← mul_div_assoc,div_eq_div_iff (den_ne v hx) (away_conj hi hw)]
  have ne : z + I ≠ 0 := by simpa using away_conj hi (show 0 < z.im from hz)
  have e : conj m.b * (k*cay I z) = ((r:ℂ)+I*y)*cay I z := by
    rw [kb,map_mul,map_sub,map_mul,conj_ofReal,conj_I,conj_ofReal,neg_mul,sub_neg_eq_add]
    linear_combination ((r:ℂ)+I*y)*cay I z*kk
  unfold den
  rw [e,ka,kb]
  simp only [cay,map_add,map_mul,conj_I,conj_ofReal,sub_neg_eq_add]
  field_simp
  linear_combination (-2 * k * I)*wz + (-4*k*I*y)*I_sq

open Bands in
/-- The disk deck group acts transitively on each fiber. -/
theorem same_fiber {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p : ℂ → X}
    (cov : IsCoveringMap (disk.domRestrict p))
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk)
    {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) (eq : p z = p w) :
    ∃ m, Deck p m ∧ m.act w = z := by
  obtain ⟨a,va,ea⟩ := boost hz
  obtain ⟨b,vb,eb⟩ := boost hw
  have cp : IsCoveringMap (disk.domRestrict (p ∘ a.act)) :=
    cov.comp_homeomorph (auto va)
  have cq : IsCoveringMap (disk.domRestrict (p ∘ b.act)) :=
    cov.comp_homeomorph (auto vb)
  obtain ⟨r,hr,rel⟩ := disk_rotation cp cq
    (hol.comp (Deck.hol va).mdifferentiableOn (maps va))
    (hol.comp (Deck.hol vb).mdifferentiableOn (maps vb))
    (by simp only [Function.comp_apply,ea,eb,eq])
  obtain ⟨m,vm,em⟩ := rotate hr
  have vi := inv_valid vb
  refine ⟨a*m*b⁻¹, ⟨mul_valid (mul_valid va vm) vi,?_⟩,?_⟩
  · intro x hx
    have eq' := rel _ (maps vi hx)
    simp only [Function.comp_apply,inv_act vb hx] at eq'
    rw [act_mul (mul_valid va vm) vi hx,act_mul va vm (maps vi hx),em,eq']
  · rw [act_mul (mul_valid va vm) vi hw,act_mul va vm (maps vi hw),em,
      show b⁻¹.act w = 0 from eb ▸ act_inv vb origin,mul_zero,ea]

end Surface.Collar.Holonomy
end
