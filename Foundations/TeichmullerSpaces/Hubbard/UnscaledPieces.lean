/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatPieces
public import Foundations.TeichmullerSpaces.Hubbard.SourceArea

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] in
private theorem regular_nonempty (nz : ∃ x, x ∉ q.zeroLocus) : (singularSet q)ᶜ.Nonempty := by
  have d := (regular_part (singularSet_finite nz) isOpen_univ).1
  simp only [sdiff_eq,univ_inter,closure_univ] at d
  by_contra no
  rw [Set.not_nonempty_iff_eq_empty.mp no,closure_empty] at d
  exact empty_ne_univ d

/-- The identity pairing at unit stretch supplies the auxiliary area measure. -/
theorem identity_atlas (nz : ∃ x, x ∉ q.zeroLocus) :
    Nonempty (StretchAtlas q (Homeomorph.refl X) (show (0:ℝ) < 1 from zero_lt_one)) := by
  let R := (singularSet q)ᶜ
  have nonempty : R.Nonempty := regular_nonempty nz
  let : Nonempty R := nonempty.to_subtype
  have loc (x : R) : ∃ (D : Set ℂ) (f : ℂ → X), IsOpen D ∧ 0 ∈ D ∧ f 0 = x.val ∧
      NaturalDevelopment q D f ∧ InjOn f D ∧ IsOpen (f '' D) := by
    obtain ⟨_,D,_,f,_,od,_,z0,_,fx,_,_,_,ri,_,nat,_⟩ :=
      regular_local_development (show x.val ∉ singularSet q from x.property)
    exact ⟨D,f,od,z0,fx,nat,ri.injOn,band_image_open od nat⟩
  choose D f op z0 center nat inj im using loc
  have cover : R ⊆ ⋃ x : R, f x '' D x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,0,z0 _,center _⟩
  obtain ⟨a,ca⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover
    (fun x => f x '' D x) im cover
  refine ⟨⟨D ∘ a,f ∘ a,fun n => op _,fun n => nat _,fun n => inj _,
    fun n => im _,Subset.antisymm ?_ ca,?_⟩⟩
  · apply iUnion_subset
    rintro n _ ⟨z,hz,rfl⟩
    exact (nat (a n)).avoids_singularSet hz
  intro n
  have e : stretchHomeo (show (0:ℝ) < 1 from zero_lt_one) = Homeomorph.refl ℂ := by
    ext z
    change stretch 1 (1/1) z = z
    simp [stretch_apply,re_add_im]
  simpa [transported,e] using (nat (a n)).hol

theorem flat_pieces_unit (a : q.area univ = 1) {L : ℝ} (lp : 0 < L) :
    ∃ G : Set (Set X), G.Finite ∧ G.PairwiseDisjoint id ∧ closure (⋃ U ∈ G, U) = univ ∧
      ∀ U ∈ G, FlatPiece q L U := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨C⟩ := identity_atlas (coefficient_nonzero_of_area a)
  let := C.source_finite
  exact flat_pieces C a lp

theorem proposition_5_3_4_unit (a : q.area univ = 1) {L : ℝ} (lp : 0 < L) :
    ∃ G : Set (Set X), G.Finite ∧ G.PairwiseDisjoint id ∧ closure (⋃ U ∈ G, U) = univ ∧
      ∀ U ∈ G, IsOpen U ∧ (CylinderImage q U ∨ LongImage q L U) := by
  obtain ⟨G,fin,dis,cov,data⟩ := flat_pieces_unit a lp
  exact ⟨G,fin,dis,cov,fun U m => (data U m).geometry⟩

theorem area_positive (nz : ∃ x, x ∉ q.zeroLocus) : 0 < q.area univ := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨C⟩ := identity_atlas nz
  have nonempty := regular_nonempty nz
  obtain ⟨x,hx⟩ := nonempty
  rw [← C.cover] at hx
  obtain ⟨n,z,hz,_⟩ := mem_iUnion.mp hx
  have m := C.source_natural_injOn (C.op n) (C.nat n) Subset.rfl
    (C.op n).measurableSet (C.inj n)
  have p : 0 < C.sourceArea univ := by
    apply lt_of_lt_of_le _ (measure_mono (subset_univ (C.f n '' C.D n)))
    rw [m]; exact (C.op n).measure_pos volume ⟨z,hz⟩
  rw [C.source_ofReal MeasurableSet.univ] at p
  exact ENNReal.ofReal_pos.mp p
end Teichmuller.Hubbard
