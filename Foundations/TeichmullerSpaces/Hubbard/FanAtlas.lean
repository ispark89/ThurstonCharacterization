/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FanVectors

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat RiemannSurface.Flat.ConeFan
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
namespace Fan
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X} {q : QuadraticDifferential P} {p : X} (L : LocalFan q p) {r K : ℝ}

def domain (r : ℝ) := ⋃ j, L.g j '' square r

def patch (m : ℕ) (K r : ℝ) := ⋃ j : Axis m, faceVec K j '' square r

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem compact_domain (lt : 2*r < L.R) : IsCompact (domain L r) :=
  isCompact_iUnion fun i => (square_compact r).image_of_continuousOn
    ((L.ct i).mono (square_subset_triangle lt.le))

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem apex_nhds (rp : 0 < r) : domain L r ∈ 𝓝 p :=
  (L.square_covers rp).mono fun _ h => mem_iUnion.mpr h

open Classical in
def toCone (K r : ℝ) (x : X) : Model L.order :=
  if h : ∃ v, ∃ i, ∃ z ∈ square r, L.g i z = x ∧ faceVec K i z = v
  then h.choose else faceVec K (0 : Axis L.order) 0

variable (kp : 0 < K) (lt : 2*r < L.R)
include kp lt
omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem cone_face (i : Axis L.order) {z : ℂ} (hz : z ∈ square r) :
    toCone L K r (L.g i z) = faceVec K i z := by
  have h : ∃ v, ∃ j, ∃ w ∈ square r, L.g j w = L.g i z ∧ faceVec K j w = v :=
    ⟨_,i,z,hz,rfl,rfl⟩
  obtain ⟨j,w,hw,e,f⟩ := h.choose_spec
  rw [toCone,dite_eq_left h,← f]
  exact (face_iff L kp lt j i hw hz).mp e

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem cone_bij : BijOn (toCone L K r) (domain L r) (patch L.order K r) := by
  constructor
  · intro x hx
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,z,hz,(cone_face L kp lt i hz).symm⟩
  constructor
  · intro x hx y hy e
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j,w,hw,rfl⟩ := mem_iUnion.mp hy
    rw [cone_face L kp lt i hz,cone_face L kp lt j hw] at e
    exact (face_iff L kp lt i j hz hw).mpr e
  intro v hv
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hv
  exact ⟨_,mem_iUnion.mpr ⟨i,z,hz,rfl⟩,cone_face L kp lt i hz⟩

omit [IsManifold 𝓘(ℂ) ω X] in
theorem cone_continuous : ContinuousOn (toCone L K r) (domain L r) := by
  apply continuousOn_iff_isClosed.mpr
  intro C hc
  let S := fun i : Axis L.order => square r ∩ faceVec K i ⁻¹' C
  have eq : toCone L K r ⁻¹' C ∩ domain L r = ⋃ i, L.g i '' S i := by
    refine subset_antisymm ?_ (iUnion_subset ?_)
    · rintro x ⟨h,hx⟩
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,z,⟨hz,show faceVec K i z ∈ C by rw [← cone_face L kp lt i hz]; exact h⟩,rfl⟩
    rintro i _ ⟨z,⟨hz,m⟩,rfl⟩
    exact ⟨show toCone L K r (L.g i z) ∈ C by rw [cone_face L kp lt i hz]; exact m,
      mem_iUnion.mpr ⟨i,z,hz,rfl⟩⟩
  refine ⟨_,?_,(inter_eq_left.mpr inter_subset_right).symm⟩
  rw [eq]
  exact (isCompact_iUnion fun i =>
    ((square_compact r).inter_right (hc.preimage (faceVec_continuous K i))).image_of_continuousOn
    ((L.ct i).mono (inter_subset_left.trans (square_subset_triangle lt.le)))).isClosed

def atlas (kp : 0 < K) (lt : 2*r < L.R) : ↥(domain L r) ≃ₜ ↥(patch L.order K r) :=
  let _ := isCompact_iff_compactSpace.mp (compact_domain L lt)
  Continuous.homeoOfEquivCompactToT2 (f := (cone_bij L kp lt).equiv)
    ((cone_continuous L kp lt).domRestrict.subtype_mk _)

end Fan
end Teichmuller.Hubbard
