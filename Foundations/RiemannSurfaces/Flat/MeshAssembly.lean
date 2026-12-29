/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.SingularDissection
public import Foundations.RiemannSurfaces.Flat.BoxTriangles
public import Foundations.SurfaceTopology.Bigon.BigonCorners

@[expose] public section
/-! # A finite geometric dissection of the actual returning disk

The open triangles are disjoint, and the closed triangles are embedded
and cover the disk exactly. This permits vertices of one patch on the
side of another patch. Edge refinement and a cell count are separate.
-/
open Complex Set Topology Filter Surface Surface.Disk Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat.Mesh
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}
  {q : QuadraticDifferential P} {π : ℂ → X}

namespace Face

variable (R : Face q π)

def closedRegion := R.f '' closure (box R.a R.b R.c R.d)
def tri (i : Bool) := R.f '' boxTriangle R.a R.b R.c R.d i
def closedTri (i : Bool) := R.f '' boxTriangleClosed R.a R.b R.c R.d i

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem closure_eq : closure R.region = R.closedRegion := by
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) R.ct.image_closure
  exact ((box_compact R.ab R.cd).image_of_continuousOn R.ct).isClosed

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem open_region : IsOpen R.region := by
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  exact plane_surface_open (box_open _ _ _ _) (R.ct.mono subset_closure) (R.inj.mono subset_closure)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem tri_sub (i : Bool) : R.tri i ⊆ R.region := image_mono (boxTriangle_subset _ _ _ _ i)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem tri_open (i : Bool) : IsOpen (R.tri i) := by
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  have sub := (boxTriangle_subset R.a R.b R.c R.d i).trans subset_closure
  exact plane_surface_open (boxTriangle_open _ _ _ _ _) (R.ct.mono sub) (R.inj.mono sub)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem tri_closure (i : Bool) : closure (R.tri i) = R.closedTri i := by
  have sub := closure_mono (boxTriangle_subset R.a R.b R.c R.d i)
  rw [closedTri,← boxTriangle_closure R.ab R.cd]
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) (R.ct.mono sub).image_closure
  exact ((boxTriangle_compact R.ab R.cd i).image_of_continuousOn (R.ct.mono sub)).isClosed

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem tri_embedded (i : Bool) :
    ContinuousOn R.f (boxTriangleClosed R.a R.b R.c R.d i) ∧
    InjOn R.f (boxTriangleClosed R.a R.b R.c R.d i) := by
  rw [← boxTriangle_closure R.ab R.cd]
  have sub := closure_mono (boxTriangle_subset R.a R.b R.c R.d i)
  exact ⟨R.ct.mono sub,R.inj.mono sub⟩

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem tri_cover : (⋃ i, R.closedTri i) = R.closedRegion := by
  simp only [closedTri,← boxTriangle_closure R.ab R.cd,← image_iUnion,
    boxTriangle_cover R.ab R.cd,closedRegion]

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem tri_disjoint {i j : Bool} (ne : i ≠ j) : Disjoint (R.tri i) (R.tri j) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
  have e := R.inj (subset_closure (boxTriangle_subset _ _ _ _ j hw))
    (subset_closure (boxTriangle_subset _ _ _ _ i hz)) eq
  exact disjoint_left.mp (boxTriangle_pairwise _ _ _ _ ne) hz (e ▸ hw)

end Face

/-- Finite actual rectangles with no overlaps of open faces. -/
structure Tiling (q : QuadraticDifferential P) (π : ℂ → X) (B : Set ℂ) where
  J : Type
  [fin : Fintype J]
  face : J → Face q π
  cover : (⋃ j, (face j).closedRegion) = B
  separate : Pairwise fun i j => Disjoint (face i).region (face j).region
  four : ∀ y ∈ interior B, π y ∈ unmarkedZeros q →
    ∃ g : Fin 4 → J, Function.Injective g ∧ ∀ k, y ∈ (face (g k)).closedRegion

attribute [instance] Tiling.fin

/-- Compact disk dissection, including all interior cone points. -/
theorem disk_tiling (loc : IsLocalHomeomorph π) (closed : (Presentation.charts X).ClosedLeaves q)
    {B : Set ℂ} (disk : Nonempty (UnitDisk ≃ₜ B))
    (bd : Aligned q π (frontier B)) (av : ∀ y ∈ B, π y ∉ P)
    (reg : ∀ y ∈ frontier B, π y ∉ singularSet q) : Nonempty (Tiling q π B) := by
  classical
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let E := DiskRegion.of_homeomorph disk.some
  have cb : IsCompact B := isCompact_iff_compactSpace.mpr E.e.compactSpace
  have kc : IsCompact (closure (interior B)) := by rw [E.closure_interior]; exact cb
  obtain ⟨S,sf,valid,sep,cov,multi⟩ := singular_dissection loc closed isOpen_interior kc
    (bd.mono frontier_interior_subset) (by rw [E.closure_interior]; exact av)
    (fun y hy => reg y (frontier_interior_subset hy))
  let : Fintype S := sf.fintype
  choose R hR using (fun i : S => (valid i.val i.property).2)
  refine ⟨⟨S,R,?_,?_,?_⟩⟩
  · have eq : closure (⋃₀ S) = B := by
      rw [← E.closure_interior]
      exact Subset.antisymm (closure_mono (sUnion_subset_iff.mpr
        (fun s hs => (valid s hs).1))) (closure_minimal cov isClosed_closure)
    rw [sUnion_eq_iUnion,closure_iUnion_of_finite] at eq
    simpa only [hR,Face.closure_eq] using eq
  · intro i j ne
    rw [← hR i,← hR j]
    exact disjoint_left.mpr (fun x hx hy =>
      ne (Subtype.ext (sep _ i.property _ j.property x hx hy)))

  · intro y hy hs
    obtain ⟨g,ig,mem⟩ := multi y hy hs
    let h : Fin 4 → S := fun i => ⟨g i,(mem i).1⟩
    refine ⟨h,fun i j e => ig (congrArg Subtype.val e),fun i => ?_⟩
    rw [← Face.closure_eq,← hR]
    exact (mem i).2

namespace Tiling
variable {B : Set ℂ} (T : Tiling q π B)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- The square cutouts and regular patches give actual closed triangles
covering the original disk, including boundary points and zeros. -/
theorem triangles_cover : (⋃ p : T.J × Bool, (T.face p.1).closedTri p.2) = B := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hz⟩ := mem_iUnion.mp h
    have mem : z ∈ (T.face i).closedRegion := by rw [← Face.tri_cover]; exact mem_iUnion.mpr ⟨j,hz⟩
    exact T.cover ▸ (mem_iUnion.mpr ⟨i,mem⟩ : z ∈ ⋃ k, (T.face k).closedRegion)
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ k, (T.face k).closedRegion from T.cover.symm ▸ h)
    rw [← Face.tri_cover] at hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨(i,j),hj⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem triangles_disjoint : Pairwise fun p r : T.J × Bool =>
    Disjoint ((T.face p.1).tri p.2) ((T.face r.1).closedTri r.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ne
  change Disjoint ((T.face i).tri a) ((T.face j).closedTri b)
  rw [← Face.tri_closure]
  apply Disjoint.closure_right _ (Face.tri_open _ _)
  by_cases e : i = j
  · subst j
    exact Face.tri_disjoint _ (fun h => ne (by rw [h]))
  · exact (T.separate e).mono (Face.tri_sub _ _) (Face.tri_sub _ _)

end Tiling
end RiemannSurface.Flat.Mesh
