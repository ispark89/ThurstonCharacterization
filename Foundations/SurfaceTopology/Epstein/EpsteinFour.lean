/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPlanar
public import Foundations.SurfaceTopology.Epstein.EpsteinTwoCharts

/-! # Capped models for an essential cut of a four-punctured sphere -/
@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
open Pants
variable {S : Type} [TopologicalSpace S] (D : Cut S) {j : S → Y}

theorem rim_essential (hj : IsOpenEmbedding j)
    (ess : EssentialCurve (range j)ᶜ (j '' D.level mid)) (i : Bool) :
    EssentialCurve (range j)ᶜ (D.rim j i) := by
  obtain ⟨H,a,b,_⟩ := D.to_core i
  let u := j ∘ H.b
  let e := ((hj.continuous.comp H.b.continuous).isClosedEmbedding (hj.injective.comp H.inj)).isEmbedding.toHomeomorph
  have off : Disjoint (range u) (range j)ᶜ :=
    disjoint_left.mpr (by rintro _ ⟨p,rfl⟩ h; exact h (mem_range_self _))
  have h := (surface_annulus_boundary_isotopic_general e
    hj.isOpen_range.isClosed_compl off).symm
  have eq (t : I) : annulusLevel e t = j '' H.level t :=
    range_comp j (fun z => H.b (z,t))
  rw [eq,eq,b,a] at h
  obtain ⟨g,⟨G,_⟩,m⟩ := h
  have keep : g '' (range j)ᶜ = (range j)ᶜ :=
    (image_congr (g:=id) (f:=g) (fun x hx => (G.apply_one x).symm.trans (G.eq_fst 1 hx))).trans
      (image_id _)
  rw [rim,← m]
  exact ess.image g keep

theorem model_four [T2Space S] [ChartedSpace Plane S] [ConnectedSpace S]
    (hj : IsOpenEmbedding j) (fin : (range j)ᶜ.Finite) (four : (range j)ᶜ.ncard ≤ 4)
    (ess : EssentialCurve (range j)ᶜ (j '' D.level mid))
    (x : D.caps.Space) : PlaneOrSphere (pathComponent x) := by
  apply D.model_of_small_sides hj.continuous hj.injective _ x
  intro i
  have e := D.rim_essential hj ess i
  obtain ⟨a,ha,b,hb,ne,pa,pb⟩ := e.2.2 _ (D.rim_core hj.injective i)
  have sub : ({a,b} : Set Y) ⊆ (range j)ᶜ := by
    rintro _ (rfl|rfl) <;> assumption
  have small := ncard_sdiff_add_ncard_of_subset sub fin
  rw [ncard_pair ne] at small
  have incl : D.outer j i ∩ (range j)ᶜ ⊆ (range j)ᶜ \ {a,b} := by
    rintro z ⟨m,h⟩
    exact ⟨h,by rintro (rfl|rfl); exact m pa; exact m pb⟩
  by_cases h : ((range j)ᶜ \ {a,b}).ncard = 2
  · obtain ⟨p,q,_,eq⟩ := ncard_eq_two.mp h
    exact ⟨p,q,incl.trans eq.subset⟩
  obtain ⟨p,s⟩ := (ncard_le_one_iff_subset_singleton (fin.sdiff (t:={a,b}))).mp (by omega)
  exact ⟨p,p,by simpa using incl.trans s⟩
end Surface.Epstein.Cut
end
