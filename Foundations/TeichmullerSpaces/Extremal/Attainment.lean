/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.InverseRing
public import Foundations.TeichmullerSpaces.Extremal.ExtremalReduction

@[expose] public section
open Quasiconformal.Rings Surface Surface.FiniteType
/-! # Attainment in a compact family of marked maps

For a fixed map the admissible constants include their infimum. The
image cylinder can be fixed once, since its modulus depends only on
its region. For variable maps we intersect closed sublevels in a
compact family, which may be normalized to remove automorphisms.
No metric on the space of marked classes enters this argument. -/
open Surface Thurston Set
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Extremal

/-- An arbitrary nonempty collection of distortion constants for a
single homeomorphism can be replaced by its infimum. -/
theorem _root_.Surface.FiniteType.RingQC.csInf {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {g : X ≃ₜ Y} {s : Set ℝ} (hs : s.Nonempty)
    (qc : ∀ K ∈ s, RingQC K g) : RingQC (sInf s) g := by
  have one : 1 ≤ sInf s := le_csInf hs fun K hk => (qc K hk).1
  refine ⟨one,fun A => ?_⟩
  obtain ⟨K,hK⟩ := hs
  obtain ⟨B,e,_,_⟩ := (qc K hK).2 A
  have pa : 0 < A.modulus := div_pos A.hpos A.cpos
  have pb : 0 < B.modulus := div_pos B.hpos B.cpos
  have test (J : ℝ) (hj : J ∈ s) :
      A.modulus / B.modulus ≤ J ∧ B.modulus / A.modulus ≤ J := by
    obtain ⟨C,u,lo,hi⟩ := (qc J hj).2 A
    rw [cylinder_modulus_unique C B (u.trans e.symm)] at lo hi
    exact ⟨(div_le_comm₀ (zero_lt_one.trans_le (qc J hj).1) pb).mp lo,
      (div_le_iff₀ pa).mpr hi⟩
  refine ⟨B,e,(div_le_comm₀ (zero_lt_one.trans_le one) pb).mpr ?_,(div_le_iff₀ pa).mp ?_⟩
  · exact le_csInf ⟨K,hK⟩ fun J hj => (test J hj).1
  · exact le_csInf ⟨K,hK⟩ fun J hj => (test J hj).2

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.analytic

/-- A marked distortion sublevel in the compact-open topology. -/
def Representatives (M N : MarkedRiemannSurface S P) (K : ℝ) :
    Set C(M.X,N.X) :=
  {u | ∃ g : M.X ≃ₜ N.X, g.toContinuousMap = u ∧ RingQC K g ∧
    IsOrientationPreservingMarking (M.f.trans g) ∧
    SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P}

variable {M N : MarkedRiemannSurface S P} {K L K₀ : ℝ}

theorem representatives_nonempty :
    (Representatives M N K).Nonempty ↔ RepresentsQC M N K := by
  constructor
  · rintro ⟨_,g,_,h⟩
    exact ⟨g,h⟩
  · rintro ⟨g,h⟩
    exact ⟨_,g,rfl,h⟩

theorem representatives_mono (h : K ≤ L) :
    Representatives M N K ⊆ Representatives M N L := by
  rintro _ ⟨g,e,q,o,i⟩
  exact ⟨g,e,q.mono h,o,i⟩

/-- Taking the infimum of permitted bounds for each fixed map commutes
with forming the sublevel. -/
theorem representatives_csInf {s : Set ℝ} (hs : s.Nonempty) :
    Representatives M N (sInf s) = ⋂ K ∈ s, Representatives M N K := by
  apply Subset.antisymm
  · intro u hu
    have qc := hu.choose_spec.2.1
    have lb : BddBelow s := by
      by_contra h
      have bad := qc.1
      rw [Real.sInf_of_not_bddBelow h] at bad
      exact one_pos.not_ge bad
    exact mem_iInter₂.mpr fun _ h => representatives_mono (csInf_le lb h) hu
  · intro u hu
    obtain ⟨K,hK⟩ := hs
    obtain ⟨g,e,_,o,i⟩ := mem_iInter₂.mp hu K hK
    refine ⟨g,e,RingQC.csInf ⟨K,hK⟩ ?_,o,i⟩
    intro J hJ
    obtain ⟨f,eq,q,_⟩ := mem_iInter₂.mp hu J hJ
    have same : f = g := Homeomorph.ext fun x =>
      congrArg (fun t : C(M.X,N.X) => t x) (eq.trans e.symm)
    exact same ▸ q

/-- A normalized subset may be used whenever it intersects every
nonempty sublevel and its intersections with sublevels are compact.
This statement allows noncompact automorphism groups. -/
theorem attainment_in_family (F : Set C(M.X,N.X)) (exists₀ : RepresentsQC M N K₀)
    (hits : ∀ K, RepresentsQC M N K → (F ∩ Representatives M N K).Nonempty)
    (cp : ∀ K, RepresentsQC M N K → IsCompact (F ∩ Representatives M N K)) :
    (F ∩ Representatives M N (sInf {K | RepresentsQC M N K})).Nonempty := by
  let s : Set ℝ := {K | RepresentsQC M N K}
  let : Nonempty s := ⟨⟨K₀,exists₀⟩⟩
  let R (j : s) := F ∩ Representatives M N j.val
  have d : Directed (· ⊇ ·) R := by
    intro a b
    rcases le_total a.val b.val with h|h
    · exact ⟨a,Subset.rfl,inter_subset_inter_right _ (representatives_mono h)⟩
    · exact ⟨b,inter_subset_inter_right _ (representatives_mono h),Subset.rfl⟩
  have compact (j : s) : IsCompact (R j) := cp _ j.property
  obtain ⟨u,all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    R d (fun j => hits _ j.property) compact (fun j => (compact j).isClosed)
  refine ⟨u,(mem_iInter.mp all ⟨K₀,exists₀⟩).1,?_⟩
  rw [representatives_csInf (show s.Nonempty from ⟨K₀,exists₀⟩)]
  exact mem_iInter₂.mpr fun J hJ => (mem_iInter.mp all ⟨J,hJ⟩).2

/-- A single nonempty compact sublevel suffices when the lower sublevels
are closed. In particular no compactness for arbitrarily large distortion
is required. -/
theorem attainment (exists₀ : (Representatives M N K₀).Nonempty)
    (cp : IsCompact (Representatives M N K₀))
    (cl : ∀ K ≤ K₀, IsClosed (Representatives M N K)) :
    ∃ L, RepresentsQC M N L ∧ ∀ J, RepresentsQC M N J → L ≤ J := by
  have cut (K : ℝ) : Representatives M N K₀ ∩ Representatives M N K =
      Representatives M N (min K₀ K) := by
    rcases le_total K₀ K with h|h
    · rw [min_eq_left h,inter_eq_self_of_subset_left (representatives_mono h)]
    · rw [min_eq_right h,inter_eq_self_of_subset_right (representatives_mono h)]
  have hits (K : ℝ) (h : RepresentsQC M N K) :
      (Representatives M N K₀ ∩ Representatives M N K).Nonempty := by
    rw [cut]
    rcases le_total K₀ K with e|e
    · rw [min_eq_left e]
      exact exists₀
    · rw [min_eq_right e]
      exact representatives_nonempty.mpr h
  have compact (K : ℝ) (_ : RepresentsQC M N K) :
      IsCompact (Representatives M N K₀ ∩ Representatives M N K) := by
    rw [cut]
    exact cp.of_isClosed_subset (cl _ (min_le_left _ _)) (representatives_mono (min_le_left _ _))
  have ne := attainment_in_family _ (representatives_nonempty.mp exists₀) hits compact
  have lb : BddBelow {K | RepresentsQC M N K} :=
    ⟨1,by rintro K ⟨_,q,_⟩; exact q.1⟩
  exact ⟨_,representatives_nonempty.mp (ne.mono inter_subset_right),fun _ h => csInf_le lb h⟩

/-- For a normal family whose fixed-constant sets are compact, closedness
is automatic in the Hausdorff compact-open function space. -/
theorem attainment_of_compact (exists₀ : RepresentsQC M N K₀)
    (cp : ∀ K ≤ K₀, IsCompact (Representatives M N K)) :
    ∃ L, RepresentsQC M N L ∧ ∀ J, RepresentsQC M N J → L ≤ J :=
  attainment (representatives_nonempty.mpr exists₀) (cp K₀ le_rfl)
    (fun K h => (cp K h).isClosed)

end Teichmuller.Extremal
end
