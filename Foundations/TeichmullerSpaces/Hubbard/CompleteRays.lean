/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ProngGraph

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}

omit [T2Space X] in
theorem countable_inverse (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {S : Set X} (sc : S.Countable) : (D ∩ f ⁻¹' S).Countable := by
  have one (p : X) : (D ∩ f ⁻¹' {p}).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro x ⟨xd,xp⟩
    obtain ⟨V,vo,xv,_,inj⟩ := nf.locally_injective q op xd
    refine ⟨V,vo,?_⟩
    ext y
    constructor
    · exact fun h => inj h.1 xv (Eq.trans (show f y = p from h.2.2) (show f x = p from xp).symm)
    · rintro rfl
      exact ⟨xv,xd,xp⟩
  apply (sc.biUnion (fun p _ => one p)).mono
  exact fun x h => mem_iUnion₂.mpr ⟨f x,h.2,h.1,rfl⟩

variable [CompactSpace X] [ConnectedSpace X]
theorem endpoint_countable (nz : ∃ x, x ∉ q.zeroLocus)
    (op : IsOpen D) (nd : NaturalDevelopment q D f) :
    (endpointBases f D (singularSet q)).Countable := by
  let W := D
  let S := singularSet q
  have sc := (singularSet_finite nz).countable
  have wd : W ⊆ D := Subset.rfl
  have sing : S ⊆ singularSet q := Subset.rfl
  classical
  let c (p : S) : ConeCoordinate q p := Classical.choice (coneCoordinate_of_nonzero nz p)
  let Q : Set X := ⋃ (p : S) (k : ℕ), {y ∈ (c p).surfaceDomain |
    (c p).ζ ((c p).e.val y)^(c p).n = -(((1/((k:ℝ)+1):ℝ):ℂ)^2)}
  let : Countable S := sc.to_subtype
  have qc : Q.Countable := countable_iUnion (fun p => countable_iUnion
    (fun k => (c p).section_countable (1/((k:ℝ)+1))))
  have wc := countable_inverse op nd qc
  apply (wc.image Complex.re).mono
  intro x hx
  obtain ⟨T,ht,p,ps,seg,lim⟩ := hx
  let cp := c ⟨p,ps⟩
  have ev : ∀ᶠ (t : ℝ) in 𝓝[<] T, f ((x:ℂ)+(t:ℂ)*I) ∈ cp.surfaceDomain :=
    lim (cp.surfaceDomain_open.mem_nhds cp.surfaceDomain_mem)
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  let a := max 0 (T-δ/2)
  have ab : a < T := max_lt ht (by linarith)
  have seg' (t : ℝ) (h : t ∈ Ioo a T) : (x:ℂ)+(t:ℂ)*I ∈ W ∧
      f ((x:ℂ)+(t:ℂ)*I) ∈ cp.surfaceDomain := by
    have ta : 0 < t := (le_max_left _ _).trans_lt h.1
    have tδ : dist t T < δ := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h.2)]
      have := (le_max_right (0:ℝ) (T-δ/2)).trans_lt h.1
      linarith
    exact ⟨seg t ⟨ta,h.2⟩,ball tδ h.2⟩
  have eq := cp.terminal_power op nd ab
    (fun t h => ⟨wd (seg' t h).1,(seg' t h).2,
      fun e => nd.avoids_singularSet (wd (seg' t h).1) (e.symm ▸ sing ps)⟩) lim
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ab)
  let r : ℝ := 1/((k:ℝ)+1)
  let t := T-r
  have rp : 0 < r := by positivity
  have ti : t ∈ Ioo a T := ⟨by dsimp [t,r]; linarith,by dsimp [t]; linarith⟩
  let z : ℂ := (x:ℂ)+(t:ℂ)*I
  have qr : f z ∈ Q := by
    refine mem_iUnion.mpr ⟨⟨p,ps⟩,mem_iUnion.mpr ⟨k,?_⟩⟩
    exact ⟨(seg' t ti).2,by simpa [z,cp,t,r] using eq t ti⟩
  exact ⟨z,⟨(seg' t ti).1,qr⟩,by simp [z]⟩

def badBases (A : Transversal (opposite q)) :=
  endpointBases (sectionDevelopment (opposite q) A) (sectionDomain (opposite q) A)
    (singularSet (opposite q))

theorem complete_positive (a : q.area univ = 1) (A : Transversal (opposite q))
    {y : ℝ} (hy : -y ∈ Ioo A.l A.r) (good : -y ∉ badBases A) :
    ∀ t ≥ 0, xy t y ∈ horizontalDomain A := by
  rcases section_continuation_dichotomy (coefficient_nonzero_of_area
    ((opposite_area q univ).trans a)) A hy with h|⟨T,tp,p,ps,seg,lim⟩
  · exact fun t ht => (horizontal_domain_at A t y).mpr (h t ht)
  exact (good ⟨T,tp,p,ps,fun t h => seg t ⟨h.1.le,h.2⟩,lim⟩).elim

theorem two_rays (a : q.area univ = 1) (A B : Transversal (opposite q))
    {H : ℝ} (hp : 0 < H) (ha : ∀ y ∈ Ioo 0 H, -y ∈ Ioo A.l A.r)
    (hb : ∀ y ∈ Ioo 0 H, y ∈ Ioo B.l B.r) :
    ∃ y ∈ Ioo 0 H, (∀ t ≥ 0, xy t y ∈ horizontalDomain A) ∧
      (∀ t ≥ 0, xy t (-y) ∈ horizontalDomain B) := by
  have count (R : Transversal (opposite q)) : (badBases R).Countable :=
    endpoint_countable (coefficient_nonzero_of_area ((opposite_area q univ).trans a))
      (sectionDomain_open _ R) (sectionDevelopment_natural _ R)
  have c := ((count A).image Neg.neg).union ((count B).image (fun x => x))
  have miss : ¬ Ioo 0 H ⊆ Neg.neg '' badBases A ∪ (fun x => x) '' badBases B := by
    intro h
    have v := (c.mono h).measure_zero (volume : Measure ℝ)
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at v
    exact hp.not_ge v
  obtain ⟨y,hy,miss⟩ := Set.not_subset.mp miss
  exact ⟨y,hy,complete_positive a A (ha y hy) (fun h => miss (.inl ⟨-y,h,neg_neg _⟩)),
    complete_positive a B (by simpa using hb _ hy)
      (fun h => miss (.inr ⟨_,h,neg_neg _⟩))⟩
end Teichmuller.Hubbard
