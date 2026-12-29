/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.StripDeck
public import Foundations.RiemannSurfaces.Cylinders.AnnulusLift
public import Foundations.Quasiconformal.Rings.AnalyticQC

@[expose] public section
open RiemannSurface.Cylinders
/-! # The annulus argument in DH Proposition 7.2

Descend a periodic holomorphic test to a plane annulus. After a QC
change of target, Stoïlow factorization supplies a QC change of source.
The two-sided modulus estimate is part of the ring definition. Lifting
the marking to strips now gives the former cylinder input as a theorem.
-/
open Thurston Set Function Filter Topology
open scoped Manifold ContDiff
noncomputable section
open Surface Surface.FiniteType

namespace RiemannSurface.Cylinders.AnnulusLift

private theorem periodic {X : Type} {H : ℝ} {u : ℂ → X}
    (per : ∀ z ∈ strip H, u (z + 1) = u z) (z : ℂ) (hz : z ∈ strip H) (m : ℤ) :
    u (z + m) = u z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,per _ (by simpa [strip] using hz),ih]
  | pred i ih =>
    rw [Int.cast_sub,Int.cast_one,← add_sub_assoc]
    have eq := per (z + (↑(-↑i : ℤ) : ℂ) - 1) (by simpa [strip] using hz)
    rw [sub_add_cancel,ih] at eq
    exact eq.symm

/-- A periodic holomorphic map on a strip factors through the exponential. -/
private theorem descend {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {H : ℝ} (pos : 0 < H) (u : ℂ → X)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip H))
    (per : ∀ z ∈ strip H, u (z + 1) = u z) :
    ∃ (A : Chart H) (f : ℂ → X), IsOpen (A.f '' strip H) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (A.f '' strip H) ∧ ∀ z ∈ strip H, f (A.f z) = u z := by
  let v (z : ℂ) := Complex.exp (z*tau)
  let d (z : ℂ) := v z * tau
  have df (z : ℂ) : HasStrictDerivAt v (d z) z := by
    simpa only [one_mul,id_eq,v,d] using (HasStrictDerivAt.cexp ((hasStrictDerivAt_id z).mul_const tau))
  have nz (z : ℂ) : d z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) tau_nz
  let A : Chart H := ⟨pos,v,(show Differentiable ℂ v from
    fun z => (df z).hasDerivAt.differentiableAt).mdifferentiable.mdifferentiableOn,
    fun z _ t _ => exp_iff z t⟩
  let f := u ∘ Function.invFunOn v (strip H)
  have eq (z : ℂ) (hz : z ∈ strip H) : f (v z) = u z := by
    obtain ⟨_,right⟩ := Function.invFunOn_pos
      (show ∃ t ∈ strip H, v t = v z from ⟨z,hz,rfl⟩)
    obtain ⟨n,hn⟩ := (exp_iff _ _).mp right
    exact (congrArg u hn).trans (periodic per z hz n)
  refine ⟨A,f,isOpenMap_of_hasStrictDerivAt df nz _ (op H),?_,eq⟩
  rintro _ ⟨z,hz,rfl⟩
  let w := (df z).localInverse v (d z) z (nz z)
  have val : w (v z) = z := ((df z).eventually_left_inverse (nz z)).self_of_nhds
  have dw : DifferentiableAt ℂ w (v z) :=
    ((df z).to_localInverse (nz z)).hasDerivAt.differentiableAt
  have mem : w (v z) ∈ strip H := val.symm ▸ hz
  have dg := hol.mdifferentiableAt ((op H).mem_nhds mem)
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (dg.comp (v z) dw.mdifferentiableAt).congr_of_eventuallyEq
  filter_upwards [dw.continuousAt.eventually ((op H).eventually_mem mem),
    (df z).eventually_right_inverse (nz z)] with t ht right
  exact (congrArg f right.symm).trans (eq _ ht)

end RiemannSurface.Cylinders.AnnulusLift
namespace Surface

open RiemannSurface.Cylinders.AnnulusLift in
/-- The ring estimate of a plane QC change of coordinate suffices for
arbitrary periodic tests, including those with critical points. -/
theorem _root_.Surface.FiniteType.cylinder_transfer {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {K : ℝ} (g : X ≃ₜ Z) (qc : Surface.FiniteType.RingQC K g)
    {H : ℝ} (pos : 0 < H) (u : ℂ → X)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip H))
    (per : ∀ z ∈ strip H, u (z + 1) = u z) :
    ∃ L : ℝ, 0 < L ∧ H ≤ K * L ∧ L ≤ K * H ∧
      ∃ φ : ℂ → ℂ, ContinuousOn φ (strip L) ∧ BijOn φ (strip L) (strip H) ∧
        (∀ z ∈ strip L, φ (z + 1) = φ z + 1) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u ∘ φ) (strip L) := by
  obtain ⟨A,f,o,h,eq⟩ := descend pos u hol per
  have conn := (convex H).isPreconnected.image A.f A.hol.continuousOn
  obtain ⟨e,q,d⟩ := External.stoilow_factorization g qc o conn f h
  let C : Surface.FiniteType.Cylinder (∅ : Set ℂ) :=
    ⟨H,1,pos,one_pos,A.f,A.hol,fun _ _ => notMem_empty _,by simpa using A.deck⟩
  obtain ⟨B,im,lo,hi⟩ := q.2 C
  have E : C.modulus = H := div_one _
  rw [E] at lo hi
  obtain ⟨v,dv,iv,ev⟩ := RiemannSurface.Cylinders.unit_param B
  let D : Chart B.modulus := ⟨div_pos B.hpos B.cpos,v,dv,ev⟩
  obtain ⟨φ,c,b,t,holφ⟩ := change D A e (iv.trans im)
  refine ⟨B.modulus,D.pos,(div_le_iff₀' (zero_lt_one.trans_le q.1)).mp lo,hi,φ,c,b,t,?_⟩
  have maps : MapsTo (e ∘ A.f ∘ φ) (strip B.modulus) (e '' (A.f '' strip H)) :=
    fun _ hz => mem_image_of_mem e (mem_image_of_mem A.f (b.mapsTo hz))
  apply (d.comp holφ maps).congr
  intro z hz
  simp only [comp_apply,e.symm_apply_apply,eq _ (b.mapsTo hz)]

/-- Compatibility with the previous statement. -/
theorem External.qc_cylinder_uniformization {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {K : ℝ} (g : X ≃ₜ Z) (qc : Surface.FiniteType.RingQC K g)
    {H : ℝ} (pos : 0 < H) (u : ℂ → X)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip H))
    (per : ∀ z ∈ strip H, u (z + 1) = u z)
    (_gt : 1 < K) (_needs : ¬ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u) (strip H)) :
    ∃ L : ℝ, 0 < L ∧ H ≤ K * L ∧ L ≤ K * H ∧
      ∃ φ : ℂ → ℂ, ContinuousOn φ (strip L) ∧ BijOn φ (strip L) (strip H) ∧
        (∀ z ∈ strip L, φ (z + 1) = φ z + 1) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u ∘ φ) (strip L) :=
  Surface.FiniteType.cylinder_transfer g qc pos u hol per

namespace FiniteType

theorem uniformize {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {K : ℝ} (gt : 1 < K) (g : X ≃ₜ Z) (qc : RingQC K g)
    {H : ℝ} (pos : 0 < H) (u : ℂ → X)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip H))
    (per : ∀ z ∈ strip H, u (z + 1) = u z) :
    ∃ L : ℝ, 0 < L ∧ H ≤ K * L ∧ L ≤ K * H ∧
      ∃ φ : ℂ → ℂ, ContinuousOn φ (strip L) ∧ BijOn φ (strip L) (strip H) ∧
        (∀ z ∈ strip L, φ (z + 1) = φ z + 1) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u ∘ φ) (strip L) := by
  by_cases good : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u) (strip H)
  · have le := le_mul_of_one_le_left pos.le qc.1
    exact ⟨H,pos,le,le,id,continuousOn_id,bijOn_id _,fun _ _ => rfl,good⟩
  exact External.qc_cylinder_uniformization g qc pos u hol per gt good

end FiniteType
end Surface
end
