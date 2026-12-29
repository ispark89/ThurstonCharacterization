/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

import TeichmullerSpace.Levy
import DouadyHubbard.Main
import Foundations.SurfaceTopology.Curves.SphereBaer
import TeichmullerSpace.Example
import TeichmullerSpace.Basilica

open Surface Thurston Thurston.Sphere Set
open scoped Manifold Thurston.Sphere
namespace SemanticAudit

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S)

-- Zero represents infinity. Divisibility is the order on orbifold weights.
def Admissible (ν : S → ℕ) : Prop :=
  (∀ x, x ∉ F.P → ν x = 1) ∧ ∀ x, ν x * F.localDegree x ∣ ν (F.f x)

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
theorem least_weight : Admissible F F.weight ∧
    ∀ ν, Admissible F ν → ∀ y, F.weight y ∣ ν y := by
  refine ⟨⟨fun _ => F.weight_eq_one_off_P, F.weight_mul_localDegree_dvd⟩, ?_⟩
  intro ν h y
  apply F.weight_dvd
  rintro x n rfl
  induction n with
  | zero => simp [ThurstonMap.iterateDegree]
  | succ n ih =>
    rw [ThurstonMap.iterateDegree_succ, Function.iterate_succ_apply']
    exact (Nat.mul_dvd_mul_right ih _).trans (h.2 _)

-- Explicit marked pairs, including both postcritical image equalities.
def MarkedModel (R : Y → Y) : Prop :=
  RationalOnSphere R ∧ ∃ G : ThurstonMap Y, G.f = R ∧
    ∃ a b : S ≃ₜ Y, Positive a ∧ Positive b ∧ a '' F.P = G.P ∧ b '' F.P = G.P ∧
      SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P ∧
      ∀ x, R (b x) = a (F.f x)

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
theorem marked_iff (R : Y → Y) : MarkedModel F R ↔ Realizes F R := by
  constructor
  · rintro ⟨rat, _, _, a,b,pa,pb,_,_,iso,sq⟩
    exact ⟨a,b,pa.marking,pb.marking,rat,iso,sq⟩
  · intro h
    obtain ⟨G,rfl,⟨D⟩⟩ := h.asThurstonMap
    obtain ⟨_,_,_,_,rat,_⟩ := h
    exact ⟨rat,G,rfl,D.a,D.b,D.posA,D.posB,D.marks,D.marks_b,D.iso,D.square⟩

theorem criterion (hyp : F.HyperbolicOrbifold) :
    (∃ R, MarkedModel F R) ↔
    ∀ n (Γ : Multicurve F.P n) (stable : Γ.IsStable), (Γ.bundle stable).radius < 1 := by
  simp only [marked_iff]
  change RationalRealization F ↔ _
  rw [DouadyHubbard.theorem_1.1 S F hyp, F.hasObstruction_iff_stable]
  simp only [not_exists, not_le]

theorem uniqueness (hyp : F.HyperbolicOrbifold) (R T : Y → Y)
    (r : MarkedModel F R) (t : MarkedModel F T) :
    ∃ h : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm ∧ ∀ z, h (R z) = T (h z) := by
  obtain ⟨h,rat,sq⟩ := DouadyHubbard.theorem_1.2 S F hyp R T
    ((marked_iff F R).mp r) ((marked_iff F T).mp t)
  exact ⟨h,rat.mdifferentiable,inverse_holomorphic rat.mdifferentiable,sq⟩

theorem four_mark_test : Example.F.P.ncard = 4 ∧ Example.F.HyperbolicOrbifold ∧
    ¬ HasObstruction Example.F :=
  ⟨Example.four_marks, Example.hyperbolic,
    (DouadyHubbard.theorem_1.1 Y Example.F Example.hyperbolic).mp Example.realized⟩

open Surface.Curves

-- Homotopy of unoriented traces, in the punctured sphere itself.
def Hom (P C D : Set S) : Prop :=
  ∃ f g : ℝ → S, Simple f ∧ Simple g ∧ range f = C ∧ range g = D ∧ Free P f g

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
theorem hom_iff {C D : Set S} (c : EssentialCurve F.P C) (d : EssentialCurve F.P D) :
    Hom F.P C D ↔ CurveIsotopic F.P C D := by
  constructor
  · rintro ⟨f,g,hf,hg,rfl,rfl,free⟩
    exact (sphere_free_iff_isotopic F.sphere.some hf hg F.pcf c).mp free
  · intro iso
    let u := c.1.some.symm
    let v := d.1.some.symm
    refine ⟨walk u,walk v,walk_simple u,walk_simple v,walk_range u,walk_range v,?_⟩
    apply (sphere_free_iff_isotopic F.sphere.some (walk_simple u) (walk_simple v)
      F.pcf (by rwa [walk_range])).mpr
    rwa [walk_range,walk_range]

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
theorem stable_iff {n : ℕ} (Γ : Multicurve F.P n) :
    Γ.IsStable ↔ ∀ j D, EssentialLift F (Γ.curve j) D →
      ∃ i, Hom F.P D (Γ.curve i) := by
  constructor
  · intro h j D hd
    obtain ⟨i,hi⟩ := h j D hd
    exact ⟨i,(hom_iff F hd.2 (Γ.essential i)).mpr hi⟩
  · intro h j D hd
    obtain ⟨i,hi⟩ := h j D hd
    exact ⟨i,(hom_iff F hd.2 (Γ.essential i)).mp hi⟩

open scoped Classical in
omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
theorem entry {n : ℕ} (Γ : StableMulticurve F n) (i j : Fin n) (y : S)
    (hy : y ∈ Γ.curve j) :
    Γ.matrix i j = ∑ D ∈ (Γ.lifts j).filter (fun D => Hom F.P D (Γ.curve i)),
      (1 : ℝ) / ((D ∩ F.f ⁻¹' {y}).ncard : ℝ) := by
  classical
  have eq : (Γ.lifts j).filter (fun D => CurveIsotopic F.P D (Γ.curve i)) =
      (Γ.lifts j).filter (fun D => Hom F.P D (Γ.curve i)) := by
    ext D
    simp only [Finset.mem_filter]
    exact and_congr_right fun h => (hom_iff F ((Γ.mem_lifts j D).mp h).2 (Γ.essential i)).symm
  unfold StableMulticurve.matrix
  rw [eq]
  refine Finset.sum_congr rfl fun D hd => ?_
  rw [Γ.fiber_card j D (Finset.mem_filter.mp hd).1 y hy]

-- No supplied enumeration, restriction degrees or isotopy data.
open scoped Classical in
omit [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
theorem direct_criterion_aux {n : ℕ} (Γ : Multicurve F.P n) (hs : Γ.IsStable)
    (y : Fin n → S) (hy : ∀ j, y j ∈ Γ.curve j) :
    (Γ.bundle hs).matrix =
      (fun i j => ∑ D ∈ (Γ.essential j).finite_lifts.toFinset.filter
        (fun D => Hom F.P D (Γ.curve i)), (1 : ℝ) / ((D ∩ F.f ⁻¹' {y j}).ncard : ℝ)) := by
  funext i j
  exact entry F (Γ.bundle hs) i j (y j) (hy j)

open scoped Classical in
theorem direct_criterion (hyp : F.HyperbolicOrbifold) :
    (∃ R, MarkedModel F R) ↔
    ∀ n (Γ : Multicurve F.P n),
      (∀ j D, EssentialLift F (Γ.curve j) D → ∃ i, Hom F.P D (Γ.curve i)) →
      ∀ y : Fin n → S, (∀ j, y j ∈ Γ.curve j) →
        let A : Matrix (Fin n) (Fin n) ℝ :=
          fun i j => ∑ D ∈ (Γ.essential j).finite_lifts.toFinset.filter
            (fun D => Hom F.P D (Γ.curve i)), (1 : ℝ) / ((D ∩ F.f ⁻¹' {y j}).ncard : ℝ)
        spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1 := by
  rw [criterion F hyp]
  constructor
  · intro h n Γ st y hy
    have hs := (stable_iff F Γ).mpr st
    have b := h n Γ hs
    unfold StableMulticurve.radius at b
    rw [direct_criterion_aux F Γ hs y hy] at b
    exact b
  · intro h n Γ hs
    let y (j : Fin n) : ↥(Γ.curve j) := (Γ.essential j).1.some.symm 1
    unfold StableMulticurve.radius
    rw [direct_criterion_aux F Γ hs (fun j => (y j).val) (fun j => (y j).property)]
    exact h n Γ ((stable_iff F Γ).mp hs) _ (fun j => (y j).property)


theorem three_mark_test : Basilica.F.P.ncard = 3 ∧ Basilica.F.HyperbolicOrbifold ∧
    ∃ R, MarkedModel Basilica.F R :=
  ⟨Basilica.three_marks, Basilica.hyperbolic, _,
    (marked_iff Basilica.F _).mpr Basilica.realization⟩

#print axioms three_mark_test
#print axioms least_weight
#print axioms hom_iff
#print axioms stable_iff
#print axioms entry
#print axioms direct_criterion
#print axioms Thurston.StableMulticurve.radius_lt_one_iff
#print axioms Thurston.StableMulticurve.one_le_radius_iff
#print axioms marked_iff
#print axioms criterion
#print axioms uniqueness
#print axioms four_mark_test
#print axioms Surface.Curves.sphere_free_iff_isotopic
#print axioms Thurston.ThurstonMap.ofPowerModels
#print axioms Thurston.ThurstonMap.ext_f
#print axioms Thurston.StableMulticurve.radius_eq_of_isotopic
#print axioms DouadyHubbard.theorem_1
end SemanticAudit
