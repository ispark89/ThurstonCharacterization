/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinTheorem

@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Compact support gives joint continuity of the inverse family.
The track maps the product homeomorphically onto itself. -/
theorem ambient_track {K : Set S} (k : IsCompact K) {a : S ≃ₜ S}
    (i : SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap Kᶜ) :
    ∃ H : (I × S) ≃ₜ (I × S), (∀ t x, (H (t,x)).1 = t) ∧
      (∀ x, H (0,x) = (0,x)) ∧ (∀ x, H (1,x) = (1,a x)) ∧
      ∀ t x, x ∉ K → H (t,x) = (t,x) := by
  obtain ⟨h,hh⟩ := i
  let F (z : I × S) := (z.1,h z)
  have c : Continuous F := continuous_fst.prodMk h.continuous
  have fix (t : I) (x : S) (m : x ∉ K) : F (t,x) = (t,x) := Prod.ext rfl (h.eq_fst t m)
  have cl : IsClosedMap F := by
    intro B b
    have e : F '' B = (B ∩ {z | F z = z}) ∪ F '' ((univ ×ˢ K) ∩ B) := by
      ext z
      constructor
      · rintro ⟨⟨t,x⟩,m,rfl⟩
        by_cases n : x ∈ K
        · exact Or.inr ⟨_,⟨⟨mem_univ _,n⟩,m⟩,rfl⟩
        · rw [fix t x n]
          exact Or.inl ⟨m,fix t x n⟩
      · rintro (⟨m,p⟩|⟨y,⟨_,m⟩,p⟩)
        · exact ⟨z,m,p⟩
        · exact ⟨y,m,p⟩
    rw [e]
    exact (b.inter (isClosed_eq c continuous_id)).union
      ((((isCompact_univ.prod k).inter_right b).image c).isClosed)
  have home : IsHomeomorph F := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨c,cl,?_,?_⟩
    · rintro ⟨s,x⟩ ⟨t,y⟩ e
      obtain ⟨rfl,d⟩ := Prod.mk.inj e
      exact Prod.ext rfl ((hh s).injective d)
    · rintro ⟨t,y⟩
      obtain ⟨x,e⟩ := (hh t).surjective y
      exact ⟨(t,x),Prod.ext rfl e⟩
  exact ⟨home.homeomorph F,fun _ _ => rfl,fun x => Prod.ext rfl (h.apply_zero x),
    fun x => Prod.ext rfl (h.apply_one x),fix⟩

/-- A level-preserving homeomorphism of the product realizes the
ambient isotopy, including its prescribed boundary values. -/
theorem baer_epstein_ambient [SecondCountableTopology S] [ChartedSpace Plane S]
    [OrientedSurface S] {f g : C(Circle,S)} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (h : f.Homotopic g) (n : ¬ BoundsDisk (range f)) :
    ∃ (K : Set S) (H : (I × S) ≃ₜ (I × S)), IsCompact K ∧
      (∀ t x, (H (t,x)).1 = t) ∧ (∀ x, H (0,x) = (0,x)) ∧
      (∀ z : Circle, H (1,f z) = (1,g z)) ∧
      ∀ t x, x ∉ K → H (t,x) = (t,x) := by
  obtain ⟨K,k,a,i,e⟩ := theorem_2_1 hf hg h n
  obtain ⟨H,l,s,b,fixed⟩ := ambient_track k i
  exact ⟨K,H,k,l,s,fun z => by rw [b,e],fixed⟩

end Surface.Epstein
end

