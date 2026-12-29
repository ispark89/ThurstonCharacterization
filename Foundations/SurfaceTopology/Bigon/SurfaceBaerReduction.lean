/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.BigonCorners
public import Foundations.SurfaceTopology.Annulus.AnnulusNeighborhood
public import Foundations.SurfaceTopology.Intersection.CrossingFiniteness

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Curves
/-! # Global reduction of the Baer–Epstein problem on surfaces

Once a transverse pair is given, repeated ordinary embedded empty
bigon removal terminates. This module deliberately distinguishes the
global bigon-existence and disjoint-annulus questions from the proven
local topology. No classification or global bigon criterion is assumed
by any of its unconditional reduction results. -/
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Bigon
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  {P C D : Set S} {f g : ℝ → S}

omit [T2Space S] [ChartedSpace Plane S] in
/-- Ambient isotopies preserve being an embedded topological circle. -/
theorem CurveIsotopic.jordan_circle {A B : Set S} (h : CurveIsotopic P A B)
    (hc : Nonempty (A ≃ₜ Circle)) : Nonempty (B ≃ₜ Circle) := by
  obtain ⟨u,_,eq⟩ := h
  exact ⟨((u.image A).trans (Homeomorph.setCongr eq)).symm.trans hc.some⟩

/-- Remove all available empty bigons by a finite process. The surviving
intersections are a subset of the original intersections, and the number
removed is an even number. This is NOT the assertion that such a
bigon-free pair has minimum geometric intersection. -/
theorem eliminate_empty_bigons (hc : Nonempty (C ≃ₜ Circle))
    (hd : Nonempty (D ≃ₜ Circle)) (pc : IsClosed P) (reg : CrossesLocally C D) :
    ∃ E, CurveIsotopic P C E ∧ Nonempty (E ≃ₜ Circle) ∧ CrossesLocally E D ∧
      (E ∩ D) ⊆ C ∩ D ∧ ¬ Nonempty (EmbeddedBigon P E D) ∧
      ∃ k : ℕ, (E ∩ D).ncard + 2*k = (C ∩ D).ncard := by
  classical
  let Result (C : Set S) := ∃ E, CurveIsotopic P C E ∧ Nonempty (E ≃ₜ Circle) ∧ CrossesLocally E D ∧
    (E ∩ D) ⊆ C ∩ D ∧ ¬ Nonempty (EmbeddedBigon P E D) ∧
    ∃ k : ℕ, (E ∩ D).ncard + 2*k = (C ∩ D).ncard
  have step (n : ℕ) : ∀ C : Set S, (C ∩ D).ncard = n →
      Nonempty (C ≃ₜ Circle) → CrossesLocally C D → Result C := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn ha hr
      by_cases ex : Nonempty (EmbeddedBigon P A D)
      · let B := ex.some
        obtain ⟨A',iso,cr,eq⟩ := B.remove ha hd pc hr
        have fin := hr.finite (isCompact_iff_compactSpace.mpr ha.some.symm.compactSpace)
          (isCompact_iff_compactSpace.mpr hd.some.symm.compactSpace)
        have ne : B.x ≠ B.y := fun h => zero_ne_one (B.ia (B.a.source.trans (h.trans B.a.target.symm)))
        have sub : ({B.x,B.y} : Set S) ⊆ A ∩ D := by
          intro z hz
          have m := B.meet.symm.subset hz
          exact ⟨(B.first.symm.subset m.1).1,(B.second.symm.subset m.2).1⟩
        have num : (A' ∩ D).ncard + 2 = (A ∩ D).ncard := by
          rw [eq,← ncard_pair ne]
          exact ncard_sdiff_add_ncard_of_subset sub fin
        have lt : (A' ∩ D).ncard < n := by omega
        obtain ⟨E,ie,he,re,inc,no,k,ke⟩ := ih _ lt A' rfl (CurveIsotopic.jordan_circle iso ha) cr
        refine ⟨E,iso.trans ie,he,re,inc.trans (eq.symm ▸ sdiff_subset),no,k+1,?_⟩
        omega
      · exact ⟨A,CurveIsotopic.refl _ _,ha,hr,Subset.rfl,ex,0,by simp⟩
  exact step _ C rfl hc reg

omit [ChartedSpace Plane S] in
/-- Free homotopy survives replacement of the two curves by ambient
isotopic representatives on any Hausdorff surface. -/
theorem _root_.Surface.Curves.Free.surface_change_curves {u v : ℝ → S} (h : Free P f g)
    (hf : Simple f) (hg : Simple g) (hu : Simple u) (hv : Simple v)
    (a : CurveIsotopic P (range f) (range u)) (b : CurveIsotopic P (range g) (range v)) :
    Free P u v := by
  have l := of_iso hf hu (h.avoid hf.period) a
  have r := of_iso hg hv ((h.symm hf.period hg.period).avoid hg.period) b
  exact ((l.symm hf.period hu.period).trans h hf.period hg.period).trans r hg.period hv.period

/-- A free-homotopic transverse pair can be changed by ambient isotopy
to a free-homotopic pair without empty bigons. No sphere assumption. -/
theorem _root_.Surface.Curves.Free.surface_remove_bigons (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (pc : IsClosed P) (reg : CrossesLocally (range f) (range g)) :
    ∃ u : ℝ → S, Simple u ∧ Free P u g ∧ CurveIsotopic P (range f) (range u) ∧
      CrossesLocally (range u) (range g) ∧ ¬ Nonempty (EmbeddedBigon P (range u) (range g)) := by
  obtain ⟨E,iso,he,c,_,no,_,_⟩ := eliminate_empty_bigons hf.circle hg.circle pc reg
  let e := he.some.symm
  let u := walk e
  have ru : range u = E := walk_range e
  have su : Simple u := walk_simple e
  have iu : CurveIsotopic P (range f) (range u) := ru.symm ▸ iso
  exact ⟨u,su,h.surface_change_curves hf hg su hg iu (CurveIsotopic.refl _ _),
    iu,ru.symm ▸ c,ru.symm ▸ no⟩

/-- Assemble the essential-curve Baer–Epstein argument once the three
remaining global topological statements are separately supplied:
transverse position, existence of an empty bigon in a homotopic
intersecting transverse pair, and an unmarked annulus for
a disjoint homotopic pair. The hypotheses are explicit, not axioms.

The statements are restricted to representatives of the input
isotopy classes. In particular the annular hypothesis is not claimed
for arbitrary disjoint null-homotopic curves. -/
theorem _root_.Surface.Curves.Free.isotopic_of_global_surface_steps [CompactSpace S]
    (h : Free P f g) (hf : Simple f) (hg : Simple g) (pc : IsClosed P)
    (position : ∃ u v : ℝ → S, Simple u ∧ Simple v ∧
      CurveIsotopic P (range f) (range u) ∧ CurveIsotopic P (range g) (range v) ∧
      CrossesLocally (range u) (range v))
    (bigon : ∀ u v : ℝ → S, Simple u → Simple v → Free P u v →
      CurveIsotopic P (range f) (range u) → CurveIsotopic P (range g) (range v) →
      CrossesLocally (range u) (range v) → (range u ∩ range v).Nonempty →
      Nonempty (EmbeddedBigon P (range u) (range v)))
    (annulus : ∀ u v : ℝ → S, Simple u → Simple v → Free P u v →
      CurveIsotopic P (range f) (range u) → CurveIsotopic P (range g) (range v) →
      Disjoint (range u) (range v) →
      ∃ (A : Set S) (e : Circle × I ≃ₜ A), Disjoint A P ∧
        range u = annulusLevel e 0 ∧ range v = annulusLevel e 1) :
    CurveIsotopic P (range f) (range g) := by
  obtain ⟨u,v,hu,hv,iu,iv,cross⟩ := position
  have hom := h.surface_change_curves hf hg hu hv iu iv
  obtain ⟨w,hw,hom',iw,cr,no⟩ := hom.surface_remove_bigons hu hv pc cross
  have iw' := iu.trans iw
  have dis : Disjoint (range w) (range v) := by
    by_contra nd
    exact no (bigon w v hw hv hom' iw' iv cr (not_disjoint_iff_nonempty_inter.mp nd))
  obtain ⟨A,e,av,le,ri⟩ := annulus w v hw hv hom' iw' iv dis
  have iso := surface_annulus_boundary_isotopic e pc av
  rw [← le,← ri] at iso
  exact (iw'.trans iso).trans iv.symm

end Surface.Bigon
end
