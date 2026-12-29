/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.CoverReturn
public import Foundations.RiemannSurfaces.Flat.MeshAssembly

@[expose] public section
open Surface Surface.Curves Surface.Covering Surface.FiniteType Set Topology Function Filter
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}
  [T2Space X] [IsManifold 𝓘(ℂ) ω X] {q : QuadraticDifferential P}

/-- A cyclic vertical return gives a tiled disk in the covering plane.
The two conclusions about the triangles use their actual images in that plane.
This does not assume that the differential is integrable on the covering plane. -/
theorem cyclic_return_tiling_of_failure (A : Cylinder P) (hA : q.horizontal A)
    (closed : (Presentation.charts X).ClosedLeaves q)
    {U : Set X} (op : IsOpen U) (av : U ⊆ Pᶜ) {p : ℂ → U} (cov : IsCoveringMap p)
    {d : ℂ ≃ₜ ℂ} (deck : ∀ z, p (d z) = p z)
    {u : ℝ → ℂ} (hu : IsClosedEmbedding u) (step : ∀ t, d (u t) = u (t+1))
    {r : Quotient (deckOrbitRel d) → U} (factor : ∀ z, r (deckOrbitMap d z) = p z)
    (core : A.core = (Subtype.val ∘ p) '' range u)
    (loc : ∀ y ∈ range u, ∀ᶠ z in 𝓝 y, (p z).val ∈ A.core → z ∈ range u)
    (ret : ¬ NoCyclicVerticalReturn q d (Subtype.val ∘ r) (deckOrbitMap d '' range u)) :
    ∃ (W : Set ℂ) (F : ℂ → ℂ) (x a b : ℝ),
      IsOpen W ∧ Convex ℝ W ∧ ContinuousOn F W ∧
      NaturalDevelopment q W (Subtype.val ∘ p ∘ F) ∧ a < b ∧
      (∀ t ∈ Icc a b, verticalPoint x t ∈ W) ∧
      F (verticalPoint x a) ∈ range u ∧ F (verticalPoint x b) ∈ range u ∧
      (∀ t ∈ Ioo a b, F (verticalPoint x t) ∉ range u) ∧
      InjOn (F ∘ verticalPoint x) (Icc a b) ∧
      ∃ B : Set ℂ, Nonempty (Surface.Disk.UnitDisk ≃ₜ B) ∧
        (F ∘ verticalPoint x) '' Icc a b ⊆ frontier B ∧
        frontier B ⊆ (F ∘ verticalPoint x) '' Icc a b ∪ range u ∧
        Disjoint (interior B) ((F ∘ verticalPoint x) '' Icc a b ∪ range u) ∧
        Mesh.Aligned q (Subtype.val ∘ p) (frontier B) ∧
        (∀ y ∈ frontier B, (p y).val ∉ singularSet q) ∧
        ∃ T : Mesh.Tiling q (Subtype.val ∘ p) B,
          (⋃ i : T.J × Bool, (T.face i.1).closedTri i.2) = B ∧
          Pairwise fun i j : T.J × Bool =>
            Disjoint ((T.face i.1).tri i.2) ((T.face j.1).closedTri j.2) := by
  obtain ⟨W,F,x,a,b,wo,wc,cf,nf,ab,seg,ha,hb,miss,inj,B,homeo,b1,b2,b3,aligned,reg⟩ :=
    cyclic_return_disk_of_failure A hA cov deck hu step factor core loc ret
  have lh : IsLocalHomeomorph (Subtype.val ∘ p) :=
    op.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp cov.isLocalHomeomorph
  obtain ⟨T⟩ := Mesh.disk_tiling lh closed homeo aligned (fun y _ => av (p y).property) reg
  exact ⟨W,F,x,a,b,wo,wc,cf,nf,ab,seg,ha,hb,miss,inj,B,homeo,b1,b2,b3,aligned,reg,
    T,T.triangles_cover,T.triangles_disjoint⟩

end RiemannSurface.Flat
