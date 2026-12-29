/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.EndpointReturns

/-! Hubbard's finite first-return partition of a transverse interval.
The bad departure set consists of first hits of the endpoints and of
finite singular terminal trajectories. No interval-exchange theorem is
postulated. -/
@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard

variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finite critical departure coordinates in the horizontal parametrization. -/
def CriticalStarts (A : Transversal (opposite q)) (H : ℝ) (J : Set X) : Set ℝ :=
    {y ∈ Ioo 0 H | ∃ p ∈ singularSet (opposite q),
      Nonempty (CriticalDeparture (sectionDomain (opposite q) A)
        (sectionDevelopment (opposite q) A) J (-y) p)}

omit [MeasurableSpace X] [BorelSpace X] in
theorem criticalStarts_finite (a : q.area univ = 1) (A : Transversal (opposite q)) {H : ℝ}
    (inj : InjOn (fun y => horizontalDevelopment A (xy 0 y)) (Ioo 0 H)) :
    (CriticalStarts A H J).Finite := by
  let B : Set ℝ := {x ∈ Ioo (-H) 0 | ∃ p ∈ singularSet (opposite q),
    Nonempty (CriticalDeparture (sectionDomain (opposite q) A)
      (sectionDevelopment (opposite q) A) J x p)}
  have vi : InjOn (fun x => sectionDevelopment (opposite q) A (verticalPoint x 0)) (Ioo (-H) 0) := by
    intro x hx z hz eq
    have nx : -x ∈ Ioo 0 H := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have nz' : -z ∈ Ioo 0 H := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have e : horizontalDevelopment A (xy 0 (-x)) = horizontalDevelopment A (xy 0 (-z)) := by
      simpa [horizontal_at] using eq
    exact neg_injective (inj nx nz' e)
  have fin : B.Finite := finite_all_critical_departures
    (coefficient_nonzero_of_area ((opposite_area q univ).trans a))
    (sectionDomain_open (opposite q) A) (sectionDevelopment_natural (opposite q) A) vi
  apply (fin.image Neg.neg).subset
  rintro y ⟨hy,p,hp,dep⟩
  exact ⟨-y,⟨⟨by linarith [hy.2],by linarith [hy.1]⟩,p,hp,dep⟩,by simp⟩

/-- On each gap between finitely many marks the first return time is
constant. The entire section, apart from a finite set, is covered by
these regular first-return intervals. -/
theorem finite_return_intervals (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (a : q.area univ = 1) (A : Transversal (opposite q)) {H : ℝ} (hp : 0 < H)
    (bound : ∀ y ∈ Ioo 0 H, -y ∈ Ioo A.l A.r)
    (cl : IsClosed J)
    (start : ∀ y ∈ Ioo 0 H, horizontalDevelopment A (xy 0 y) ∈ J)
    (inj : InjOn (fun y => horizontalDevelopment A (xy 0 y)) (Ioo 0 H))
    (tr : ∀ y ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 y), horizontalDevelopment A z ∈ J ↔ z.re = 0)
    {V : Set X} (vf : V.Finite)
    (interior_hit : ∀ p ∈ J, p ∉ V → ∃ y ∈ Ioo 0 H, horizontalDevelopment A (xy 0 y) = p) :
    ∃ B : Set ℝ, B.Finite ∧ 0 ∈ B ∧ H ∈ B ∧ B ⊆ Icc 0 H ∧
      ∀ i : CutGap B, ∃ T > 0, ∀ y ∈ i.interval,
        FirstReturn (horizontalDomain A) (horizontalDevelopment A) J y T := by
  let D := horizontalDomain A
  let f := horizontalDevelopment A
  have op := horizontalDomain_open A
  have nat := horizontalDevelopment_natural A
  have nz := coefficient_nonzero_of_area (q := opposite q) ((opposite_area q univ).trans a)
  let E := {y ∈ Ioo 0 H | ∃ T, FirstReturn D f J y T ∧ f (xy T y) ∈ V}
  let B := {0,H} ∪ (CriticalStarts A H J ∪ E)
  have fin : B.Finite := ((finite_singleton H).insert 0).union
    ((criticalStarts_finite a A inj).union (finite_arrivals_at_endpoints op nat inj vf))
  have lo : 0 ∈ B := Or.inl (by simp)
  have hi : H ∈ B := Or.inl (by simp)
  have sub : B ⊆ Icc 0 H := by
    rintro y (hy|(hy|hy))
    · simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with rfl|rfl <;> simp [hp.le]
    · exact Ioo_subset_Icc_self hy.1
    · exact Ioo_subset_Icc_self hy.1
  have recur := ae_first_return_general C a A bound cl start inj
    (fun y hy => (tr y hy).mono fun _ eq => eq.mp)
  refine ⟨B,fin,lo,hi,sub,fun i => ?_⟩
  have inside : i.interval ⊆ Ioo 0 H := fun y hy =>
    ⟨(sub i.left_mem).1.trans_lt hy.1,hy.2.trans_le (sub i.right_mem).2⟩
  have noB (y : ℝ) (hy : y ∈ i.interval) : y ∉ B := fun b =>
    disjoint_left.mp i.disjoint_cuts hy b
  have noE (y : ℝ) (hy : y ∈ i.interval) {T : ℝ} (ret : FirstReturn D f J y T) :
      f (xy T y) ∉ V := fun v => noB y hy (Or.inr (Or.inr ⟨inside hy,T,ret,v⟩))
  have germ (y : ℝ) (hy : y ∈ i.interval) {T : ℝ} (ret : FirstReturn D f J y T) :
      ∀ᶠ z in 𝓝 (xy T y), f z ∈ J ↔ z.re = T := by
    obtain ⟨w,hw,eq⟩ := interior_hit _ ret.2.2.2.1 (noE y hy ret)
    have dw : xy 0 w ∈ D := by
      apply (horizontal_domain_at A 0 w).mpr
      simpa [verticalPoint] using (transversal_initial (opposite q) A (-w) (bound w hw)).1
    exact transverse_germ_of_match nat nat op op
      (ret.2.1 T ⟨ret.1.le,le_rfl⟩) dw eq.symm (tr w hw)
  -- The almost-everywhere return theorem supplies a seed in every gap.
  have mea : volume i.interval ≠ 0 := by
    rw [CutGap.interval,Real.volume_Ioo]
    simpa using i.lt
  have ne : ∃ y ∈ i.interval, ∃ T, FirstReturn D f J y T := by
    by_contra! none
    have null : volume.restrict (Ioo 0 H) {y | ¬ ∃ T, FirstReturn D f J y T} = 0 :=
      ae_iff.mp recur
    have h := measure_mono_null (show i.interval ⊆ {y | ¬ ∃ T, FirstReturn D f J y T}
      from fun y hy => fun ⟨T,ret⟩ => none y hy T ret) null
    rw [Measure.restrict_apply (show MeasurableSet i.interval from measurableSet_Ioo),inter_eq_left.mpr inside] at h
    exact mea h
  obtain ⟨w,hw,T,ret⟩ := ne
  let G := {y ∈ i.interval | FirstReturn D f J y T}
  have go : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [isOpen_Ioo.mem_nhds hy.1,
      hy.2.stable op nat cl (tr y (inside hy.1)) (germ y hy.1 hy.2)] with u hu hr
    exact ⟨hu,hr⟩
  have closure_G : closure G ∩ i.interval ⊆ G := by
    rintro y ⟨yc,hy⟩
    have not_earlier (b : ℝ) (hb : b ∈ Ioo 0 T)
        (seg : ∀ t ∈ Icc 0 b, xy t y ∈ D) (hit : f (xy b y) ∈ J) : False := by
      -- Any earlier return has a first one no later than b, obtained by compactness.
      obtain ⟨r,rr⟩ := first_return_of_hit nat cl hb.1 seg (start y (inside hy))
        ((tr y (inside hy)).mono fun _ eq => eq.mp) hit
      have rb : r ≤ b := by
        by_contra! lt
        exact rr.2.2.2.2 b ⟨hb.1,lt⟩ hit
      have e := rr.stable op nat cl (tr y (inside hy)) (germ y hy rr)
      obtain ⟨u,hu,ug⟩ := (mem_closure_iff_nhds.mp yc) _ e
      exact ((FirstReturn.unique (by exact hu : FirstReturn D f J u r) ug.2).not_lt)
        (rb.trans_lt hb.2)
    have segT : ∀ t ∈ Icc 0 T, xy t y ∈ D := by
      rcases section_continuation_dichotomy nz A (bound y (inside hy)) with full|⟨U,up,p,ps,seg,lim⟩
      · exact fun t ht => (horizontal_domain_at A t y).mpr (full t ht.1)
      · by_cases ut : U ≤ T
        · exfalso
          apply noB y hy
          right; left
          refine ⟨inside hy,p,ps,⟨U,up,seg,?_,?_,lim⟩⟩
          · simpa [f,horizontal_at] using start y (inside hy)
          · intro b hb hit
            exact not_earlier b ⟨hb.1,hb.2.trans_le ut⟩
              (fun t ht => (horizontal_domain_at A t y).mpr (seg t ⟨ht.1,ht.2.trans_lt hb.2⟩))
              (by simpa [f,horizontal_at] using hit)
        · exact fun t ht => (horizontal_domain_at A t y).mpr (seg t ⟨ht.1,ht.2.trans_lt (lt_of_not_ge ut)⟩)
    have endhit : f (xy T y) ∈ J := by
      have cxy : Continuous (fun v : ℝ => xy T v) := by unfold xy; fun_prop
      have c := ((nat.hol.mdifferentiableAt (op.mem_nhds (segT T ⟨ret.1.le,le_rfl⟩))).continuousAt).comp cxy.continuousAt
      by_contra miss
      have e := c (cl.isOpen_compl.mem_nhds miss)
      obtain ⟨u,hu,ug⟩ := (mem_closure_iff_nhds.mp yc) _ e
      exact hu ug.2.2.2.2.1
    exact ⟨hy,ret.1,segT,start y (inside hy),endhit,
      fun b hb hit => not_earlier b hb (fun t ht => segT t ⟨ht.1,ht.2.trans hb.2.le⟩) hit⟩
  have all := isPreconnected_Ioo.subset_of_closure_inter_subset go ⟨w,hw,hw,ret⟩ closure_G
  exact ⟨T,ret.1,fun y hy => (all hy).2⟩

end Teichmuller.Hubbard
