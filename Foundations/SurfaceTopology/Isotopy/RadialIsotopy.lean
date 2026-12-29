/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnulusConstruction

@[expose] public section
open Surface.Annulus Surface.Curves
/-! # Perturbing the radius of a marked round circle

A compact tube around the unit circle avoids every point of a closed
marked set disjoint from the circle. Parametrizing that tube as a closed
annulus permits simultaneous control of all interior radii.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Isotopy

/-- The radii yielding the same ambient isotopy class as the unit circle
contain a positive open interval containing 1. -/
theorem nearby_radii_closed {P : Set Y} (cl : IsClosed P)
    (av : Disjoint (OnePoint.some '' Metric.sphere (0:ℂ) 1) P) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∀ r ∈ Ioo a b,
      CurveIsotopic P (OnePoint.some '' Metric.sphere (0:ℂ) 1)
        (OnePoint.some '' Metric.sphere (0:ℂ) r) := by
  let F : Circle × ℝ → Y := fun w => ((w.2 • (w.1:ℂ) : ℂ) : Y)
  have cf : Continuous F := OnePoint.continuous_coe.comp
    (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst))
  obtain ⟨u,v,_,ov,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (1:ℝ)))
    (cl.isOpen_compl.preimage cf)
    (by
      rintro ⟨z,t⟩ ⟨_,ht⟩
      change t = 1 at ht
      change ((t • (z:ℂ) : ℂ) : Y) ∉ P
      rw [ht,one_smul]
      exact disjoint_left.mp av ⟨z,z.property,rfl⟩)
  obtain ⟨δ,pos,bound⟩ := Metric.isOpen_iff.mp ov 1 (hv (mem_singleton _))
  let ε := min (δ/2) (1/2)
  have ep : 0 < ε := lt_min (by linarith) (by norm_num)
  have es : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have es' : ε ≤ 1/2 := min_le_right _ _
  let a := 1 - ε
  let b := 1 + ε
  have ap : 0 < a := by unfold a; linarith
  have at1 : a < 1 := by unfold a; linarith
  have bt1 : 1 < b := by unfold b; linarith
  have gap : 0 < b-a := by linarith
  let R (t : I) := a + (b-a)*t.val
  have rangeR (t : I) : a ≤ R t ∧ R t ≤ b := by
    unfold R
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg gap.le t.property.1)
    · linarith [mul_le_of_le_one_right gap.le t.property.2]
  have rp (t : I) : 0 < R t := ap.trans_le (rangeR t).1
  let G : Circle × I → Y := fun w => F (w.1,R w.2)
  have cg : Continuous G := cf.comp (continuous_fst.prodMk (by unfold R; fun_prop))
  have norm (w : Circle × I) : ‖R w.2 • (w.1:ℂ)‖ = R w.2 := by
    rw [norm_smul,Real.norm_of_nonneg (rp _).le,Circle.norm_coe,mul_one]
  have inj : Injective G := by
    rintro ⟨z,t⟩ ⟨w,s⟩ eq
    have h : R t • (z:ℂ) = R s • (w:ℂ) := OnePoint.coe_injective eq
    have rt : R t = R s := (norm (z,t)).symm.trans
      ((congrArg Norm.norm h).trans (norm (w,s)))
    have ts : t = s := Subtype.ext (mul_left_cancel₀ gap.ne' (add_left_cancel rt))
    subst s
    exact Prod.ext (Subtype.ext ((smul_right_inj (rp t).ne').mp h)) rfl
  have avoid : Disjoint (range G) P := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨z,t⟩,rfl⟩
    apply sub (a := (z,R t))
    refine ⟨hu trivial,bound ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have h := rangeR t
    unfold a b at h
    constructor <;> linarith
  let e := (cg.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have circle (r : ℝ) (hr : r ∈ Ioo a b) :
      ∃ t : I, 0 < t.val ∧ t.val < 1 ∧
        annulusLevel e t = OnePoint.some '' Metric.sphere (0:ℂ) r := by
    have h0 : 0 < (r-a)/(b-a) := div_pos (sub_pos.mpr hr.1) gap
    have h1 : (r-a)/(b-a) < 1 := (div_lt_one gap).mpr (sub_lt_sub_right hr.2 _)
    let t : I := ⟨(r-a)/(b-a),h0.le,h1.le⟩
    have eq : R t = r := by
      change a + (b-a)*((r-a)/(b-a)) = r
      rw [mul_div_cancel₀ _ gap.ne']
      ring
    refine ⟨t,h0,h1,?_⟩
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨R t • (z:ℂ),mem_sphere_zero_iff_norm.mpr ((norm (z,t)).trans eq),rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hz' : ‖z‖ = R t := (mem_sphere_zero_iff_norm.mp hz).trans eq.symm
      have unit : ‖(R t)⁻¹ • z‖ = 1 := by
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (rp t)).le,hz',inv_mul_cancel₀ (rp t).ne']
      refine ⟨⟨(R t)⁻¹ • z,mem_sphere_zero_iff_norm.mpr unit⟩,?_⟩
      exact congrArg OnePoint.some (smul_inv_smul₀ (rp t).ne' z)
  refine ⟨a,b,ap,at1,bt1,?_⟩
  obtain ⟨s,h0,h1,hs⟩ := circle 1 ⟨at1,bt1⟩
  intro r hr
  obtain ⟨t,k0,k1,ht⟩ := circle r hr
  rw [← hs,← ht]
  exact annulus_level_isotopic e avoid (sphere_annulus_frontier (Homeomorph.refl Y) e)
    s t h0 h1 k0 k1

/-- A nonempty open interval of positive radii can be used to perturb
a unit circle relative to finitely many marks. -/
theorem nearby_radii {P : Set Y} (fin : P.Finite)
    (av : Disjoint (OnePoint.some '' Metric.sphere (0:ℂ) 1) P) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ r ∈ Set.Ioo a b,
      CurveIsotopic P (OnePoint.some '' Metric.sphere (0:ℂ) 1)
        (OnePoint.some '' Metric.sphere (0:ℂ) r) := by
  obtain ⟨a,b,ap,ha,hb,iso⟩ := nearby_radii_closed fin.isClosed av
  exact ⟨a,b,ap,ha.trans hb,iso⟩

end Surface.Isotopy
end
