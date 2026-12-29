/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBoundary
public import Foundations.SurfaceTopology.Annulus.SphereAnnulus
@[expose] public section
open Surface.Annulus Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Thurston.Sphere Pants
namespace Cut
variable [ChartedSpace Plane S] (A B : Cut S)

/-- The rest of the old annulus cannot enter the new one across a boundary
it misses. Test one longitudinal interval at a time. -/
theorem no_overlap (seam : A.level 1 = B.level 0)
    (start : Disjoint (A.level 0) (range B.b)) (last : Disjoint (range A.b) (B.level 1)) :
    range A.b ∩ range B.b ⊆ A.level 1 := by
  rintro _ ⟨⟨⟨z,t⟩,rfl⟩,hit⟩
  by_cases e : t = 1
  · subst t; exact ⟨z,rfl⟩
  let L : I → S := fun s => A.b (z,s)
  have c : Continuous L := A.b.continuous.comp (continuous_const.prodMk continuous_id)
  have cl := (isCompact_range B.b.continuous).isClosed
  have inside (s : I) (hs : s < 1) (h : L s ∈ range B.b) : L s ∈ interior (range B.b) := by
    by_contra n
    let E := (B.b.continuous.isClosedEmbedding B.inj).isEmbedding.toHomeomorph
    obtain ⟨⟨w,r⟩,hr⟩ := h
    have fr : (E (w,r)).val ∈ frontier (range B.b) := by
      change B.b (w,r) ∈ _
      rw [hr]; exact ⟨subset_closure ⟨_,hr⟩,n⟩
    have endpt := surface_annulus_frontier E _ fr
    rw [E.symm_apply_apply] at endpt
    rcases endpt with a|a
    · change r = 0 at a
      subst r
      have mem : L s ∈ A.level 1 := by rw [seam]; exact ⟨w,hr⟩
      obtain ⟨v,hv⟩ := mem
      have eq : (v,(1:I)) = (z,s) := A.inj hv
      exact hs.ne (Prod.mk.inj eq).2.symm
    · change r = 1 at a
      subst r
      exact disjoint_left.mp last (mem_range_self (z,s)) ⟨w,hr⟩
  have cover : Iio (1:I) ⊆ L ⁻¹' interior (range B.b) ∪ L ⁻¹' (range B.b)ᶜ := by
    intro s hs
    by_cases k : L s ∈ range B.b
    · exact Or.inl (inside s hs k)
    · exact Or.inr k
  have lt : t < 1 := lt_of_le_of_ne (show t ≤ 1 from t.property.2) e
  obtain ⟨x,_,a,b⟩ := (isPreconnected_Iio (a:=(1:I))) _ _
    (isOpen_interior.preimage c) (cl.isOpen_compl.preimage c) cover
    ⟨t,lt,inside t lt hit⟩ ⟨0,zero_lt_one,disjoint_left.mp start (show L 0 ∈ A.level 0 from ⟨z,rfl⟩)⟩
  exact (b (interior_subset a)).elim

theorem complete (D : Cut S) {f g : ℝ → S} (core : D.level mid = range f)
    (outer : A.level 0 = range g) (i : Bool)
    (seam : A.level 1 = B.level 0) (edge : B.level 1 = D.level (if i then 1 else 0))
    (avoid : Disjoint (range A.b) (range D.b)) (start : Disjoint (range g) (range B.b))
    (endonly : range B.b ∩ range D.b ⊆ B.level 1) :
    ∃ (W : Set S) (e : Circle × I ≃ₜ W), annulusLevel e 0 = range g ∧
      annulusLevel e 1 = range f := by
  have last : Disjoint (range A.b) (B.level 1) := by
    rw [edge]; exact avoid.mono_right (by rintro _ ⟨z,rfl⟩; exact mem_range_self _)
  obtain ⟨F,a,b,_,img⟩ := A.join B seam (A.no_overlap B seam (outer.symm ▸ start) last)
  have meet : range F.b ∩ range D.b ⊆ F.level 1 := by
    rw [img,b]
    rintro x ⟨h,k⟩
    exact h.elim (fun m => (disjoint_left.mp avoid m k).elim) (fun m => endonly ⟨m,k⟩)
  obtain ⟨W,e,l,r,_⟩ := D.exact_boundary F core (a.trans outer) i (b.trans edge) meet
  exact ⟨W,e,l,r⟩
end Cut
end Surface.Epstein
end
#print axioms Surface.Epstein.Cut.complete
