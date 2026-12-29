/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinCompactSide
public import Foundations.SurfaceTopology.Epstein.EpsteinSimply
public import Foundations.SurfaceTopology.Epstein.EpsteinLiftCollar
public import Foundations.SurfaceTopology.Epstein.EpsteinComponentCollar
public import Foundations.SurfaceTopology.Epstein.EpsteinTransfer
public import Foundations.SurfaceTopology.Epstein.EpsteinPoleDisk

/-!
# Reduction of the disk lemma to the closed simply connected case

The compact surface in this reduction is obtained by a second cut,
upstairs, along a closed lift. The first capped component downstairs
can have arbitrary genus, ends, and fundamental group.
-/
@[expose] public section
open Surface.Annulus Surface.Bigon
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

/-- The remaining compact recognition statement, used as an explicit
hypothesis. This definition provides no instance or proof. -/
def ClosedRecognition : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [CompactSpace M] [SimplyConnectedSpace M], Nonempty (M ≃ₜ OnePoint ℂ)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]

theorem disk_of_recognition [SimplyConnectedSpace X] (recognize : ClosedRecognition)
    {C : Set X} (b : Bicollar C) : BoundsDisk C := by
  obtain ⟨D,core,_⟩ := Cut.exists_avoiding b isClosed_empty (disjoint_empty _)
  obtain ⟨i,compact⟩ := D.compact_pole
  have := D.caps.hausdorff
  let := D.componentChartedSpace (D.cap i)
  have := D.simply_connected_component (D.cap i)
  rw [← core]
  exact D.disk_of_spherical_pole i (recognize _)

/-- Null-homotopic two-sided circle on an arbitrary connected surface. -/
theorem null_disk_of_recognition [ConnectedSpace X] (recognize : ClosedRecognition)
    {u : ℝ → X} (hu : Simple u) {x : X} (n : Move ∅ u (fun _ => x))
    (b : Bicollar (range u)) : BoundsDisk (range u) := by
  obtain ⟨E,t,s,c,a,p,cov,onto⟩ := exists_universal X
  obtain ⟨v,hv,inj,pr⟩ := closed_lift cov onto hu n
  have eq : p '' range v = range u := by rw [← range_comp,pr]
  have lift := lift_bicollar cov hv inj (eq.symm ▸ b)
  rw [← eq]
  exact descend_disk cov hv inj (disk_of_recognition recognize lift)

variable {f g : ℝ → X}

theorem Cut.disk_of_recognition (D : Cut X) (recognize : ClosedRecognition)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (b : Bicollar (range g)) : BoundsDisk (range (D.beta out)) := by
  have := D.caps.hausdorff
  let := D.componentChartedSpace (D.beta out 0)
  have : PathConnectedSpace (pathComponent (D.beta out 0)) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  obtain ⟨u,hu,eq,⟨_,n⟩,push⟩ := D.component_null hf hg free core out
  exact push (null_disk_of_recognition recognize hu n (D.component_bicollar out b eq))

variable [SecondCountableTopology X] [OrientedSurface X]

theorem annulus_of_recognition (recognize : ClosedRecognition)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (bf : Bicollar (range f)) (bg : Bicollar (range g))
    (dis : Disjoint (range f) (range g)) (essential : ¬ BoundsDisk (range g)) :
    Cut.Exact f g := by
  have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  obtain ⟨D,core,out⟩ := Cut.exists_avoiding bf cl dis
  exact D.exact_of_disk hf hg free core out essential
    (D.disk_of_recognition recognize hf hg free core out bg)

theorem transverse_of_recognition (recognize : ClosedRecognition)
    {π : ℂ → X} (cov : IsCoveringMap π) (surj : Surjective π)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (bf : Bicollar (range f)) (bg : Bicollar (range g))
    (cross : CrossesLocally (range f) (range g)) (essential : ¬ BoundsDisk (range g)) :
    CurveIsotopic ∅ (range f) (range g) := by
  apply transverse_isotopy cov surj hf hg free essential bg cross
  rintro u hu h ⟨e,_,eq⟩ dis
  have b := bf.map_injective e.continuous e.injective
  rw [eq] at b
  exact annulus_of_recognition recognize hu hg h b bg dis essential

end Surface.Epstein
end
