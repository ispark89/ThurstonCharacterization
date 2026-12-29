/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.PlanarBigonCriterion

@[expose] public section
open Surface.Annulus Surface.Curves
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Bigon
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  {π : ℂ → S} {f g : ℝ → S}

/-- Parity is needed only for the original transverse pair. Every
subsequent move preserves it by the exact two-corner count. -/
theorem _root_.Surface.Curves.Free.disjoint_of_even_planar (free : Free ∅ f g)
    (cov : IsCoveringMap π) (surj : Surjective π)
    (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    (even : Even (range f ∩ range g).ncard) :
    ∃ u : ℝ → S, Simple u ∧ Free ∅ u g ∧ CurveIsotopic ∅ (range f) (range u) ∧
      Disjoint (range u) (range g) := by
  obtain ⟨E,iso,he,cr,_,no,k,count⟩ := eliminate_empty_bigons hf.circle hg.circle isClosed_empty cross
  let u := walk he.some.symm
  have hu : Simple u := walk_simple _
  have eq : range u = E := walk_range _
  rw [← eq] at iso cr no count
  have hom := free.surface_change_curves hf hg hu hg iso (CurveIsotopic.refl _ _)
  refine ⟨u,hu,hom,iso,?_⟩
  have fin := cr.finite (isCompact_iff_compactSpace.mpr hu.circle.some.symm.compactSpace)
    (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace)
  have small : (range u ∩ range g).ncard ≤ 1 := by
    by_contra! many
    obtain ⟨a,b,ha,hb,ne⟩ := (one_lt_ncard_iff fin).mp many
    exact no (hom.planar_embedded_bigon cov surj hu hg cr inj ⟨a,ha,b,hb,ne⟩)
  obtain ⟨m,hm⟩ := even
  exact disjoint_iff_inter_eq_empty.mpr ((ncard_eq_zero fin).mp (by omega))

/-- Conditional assembly for a compact surface. The annulus input is
needed only for a disjoint representative and the fixed target. -/
theorem _root_.Surface.Curves.Free.isotopic_of_even_planar [CompactSpace S] (free : Free ∅ f g)
    (cov : IsCoveringMap π) (surj : Surjective π)
    (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    (even : Even (range f ∩ range g).ncard)
    (ann : ∀ u : ℝ → S, Simple u → Free ∅ u g → CurveIsotopic ∅ (range f) (range u) →
      Disjoint (range u) (range g) → ∃ (A : Set S) (e : Circle × I ≃ₜ A),
        range u = annulusLevel e 0 ∧ range g = annulusLevel e 1) :
    CurveIsotopic ∅ (range f) (range g) := by
  obtain ⟨u,hu,h,i,d⟩ := free.disjoint_of_even_planar cov surj hf hg cross inj even
  obtain ⟨A,e,l,r⟩ := ann u hu h i d
  have a := surface_annulus_boundary_isotopic e isClosed_empty (disjoint_empty _)
  rw [← l,← r] at a
  exact i.trans a

omit [ChartedSpace Plane S] [T2Space S] in
/-- If two complementary components accumulate at each point of the
reference circle, a transverse circle cannot meet it just once. -/
theorem no_single_crossing_of_two_sides (hf : Simple f)
    (cross : CrossesLocally (range f) (range g))
    (sides : ∀ x ∈ range g, ∃ p q : S,
      x ∈ closure (connectedComponentIn (range g)ᶜ p) ∧
      x ∈ closure (connectedComponentIn (range g)ᶜ q) ∧
      Disjoint (connectedComponentIn (range g)ᶜ p) (connectedComponentIn (range g)ᶜ q))
    (one : (range f ∩ range g).Subsingleton) : Disjoint (range f) (range g) := by
  by_contra nd
  obtain ⟨x,⟨t,rfl⟩,xg⟩ := not_disjoint_iff.mp nd
  obtain ⟨p,q,hp,hq,sep⟩ := sides _ xg
  let K := f '' Ioo t (t+1)
  have safe : K ⊆ (range g)ᶜ := by
    rintro _ ⟨s,hs,rfl⟩ sg
    obtain ⟨n,hn⟩ := hf.inj s t (one ⟨mem_range_self _,sg⟩ ⟨mem_range_self _,xg⟩)
    have h : (0:ℝ) < n := by linarith [hs.1]
    have j : (n:ℝ) < 1 := by linarith [hs.2]
    have a : (0:ℤ) < n := by exact_mod_cast h
    have b : n < 1 := by exact_mod_cast j
    omega
  have meet (z : S) (hz : f t ∈ closure (connectedComponentIn (range g)ᶜ z)) :
      (K ∩ connectedComponentIn (range g)ᶜ z).Nonempty := by
    obtain ⟨y,_,⟨s,rfl⟩,hy⟩ := mem_closure_iff.mp
      (cross.approach ⟨mem_range_self _,xg⟩ hz) univ isOpen_univ (mem_univ _)
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) s t
    have eq := (hf.period.zsmul n).sub_eq s
    have ne : t ≠ s - n • (1:ℝ) := by
      intro e
      exact connectedComponentIn_subset _ _ hy ((congrArg f e).trans eq ▸ xg)
    exact ⟨_,⟨_,⟨hn.1.lt_of_ne ne,hn.2⟩,eq⟩,hy⟩
  obtain ⟨a,ak,ap⟩ := meet p hp
  obtain ⟨b,bk,bq⟩ := meet q hq
  have bp : b ∈ connectedComponentIn (range g)ᶜ p := by
    rw [connectedComponentIn_eq ap]
    exact (isPreconnected_Ioo.image f hf.cont.continuousOn).subset_connectedComponentIn ak safe bk
  exact disjoint_left.mp sep bp bq

theorem _root_.Surface.Curves.Free.disjoint_of_two_sides (free : Free ∅ f g)
    (cov : IsCoveringMap π) (surj : Surjective π)
    (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    (sides : ∀ x ∈ range g, ∃ p q : S,
      x ∈ closure (connectedComponentIn (range g)ᶜ p) ∧
      x ∈ closure (connectedComponentIn (range g)ᶜ q) ∧
      Disjoint (connectedComponentIn (range g)ᶜ p) (connectedComponentIn (range g)ᶜ q)) :
    ∃ u : ℝ → S, Simple u ∧ Free ∅ u g ∧ CurveIsotopic ∅ (range f) (range u) ∧
      Disjoint (range u) (range g) := by
  obtain ⟨u,hu,h,i,c,one⟩ := free.planar_reduce_to_at_most_one cov surj hf hg cross inj
  exact ⟨u,hu,h,i,no_single_crossing_of_two_sides hu c sides one⟩

end Surface.Bigon
end
#print axioms Surface.Curves.Free.disjoint_of_two_sides
#print axioms Surface.Curves.Free.isotopic_of_even_planar
