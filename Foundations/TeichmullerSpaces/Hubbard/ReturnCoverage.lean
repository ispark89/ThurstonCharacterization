/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.LongTransversal

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X} {H : ℝ}

/-- Points reached from the open section before the next hit, including
departures on critical leaves. -/
def swept (D : Set ℂ) (f : ℂ → X) (J : Set X) (H : ℝ) : Set X :=
  {p | ∃ y ∈ Ioo 0 H, ∃ t > 0, (∀ s ∈ Icc 0 t, xy s y ∈ D) ∧
    (∀ s ∈ Ioc 0 t, f (xy s y) ∉ J) ∧ f (xy t y) = p}

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem stable_flight (op : IsOpen D) (nd : NaturalDevelopment q D f)
    (cl : IsClosed J) {y t : ℝ}
    (seg : ∀ s ∈ Icc 0 t, xy s y ∈ D)
    (free : ∀ s ∈ Ioc 0 t, f (xy s y) ∉ J)
    (tr : ∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J → z.re = 0) :
    ∀ᶠ w in 𝓝 y, ∀ s ∈ Ioc 0 t, f (xy s w) ∉ J := by
  obtain ⟨U,us,uo,yu⟩ := mem_nhds_iff.mp tr
  let W := (D ∩ f ⁻¹' Jᶜ) ∪ U
  have wo : IsOpen W :=
    (nd.hol.continuousOn.isOpen_inter_preimage op cl.isOpen_compl).union uo
  let F : ℝ × ℝ → ℂ := fun p => xy p.1 p.2
  have fc : Continuous F := by unfold F xy; fun_prop
  have sub : Icc 0 t ×ˢ ({y} : Set ℝ) ⊆ F ⁻¹' W := by
    rintro ⟨s,w⟩ ⟨hs,hw⟩
    change w = y at hw
    change s ∈ Icc 0 t at hs
    subst w
    rcases hs.1.eq_or_lt with e|e
    · subst s; exact Or.inr yu
    exact Or.inl ⟨seg s hs,free s ⟨e,hs.2⟩⟩
  obtain ⟨A,B,_,bo,ha,hb,cover⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (wo.preimage fc) sub
  filter_upwards [bo.mem_nhds (hb (mem_singleton y))] with w hw s hs hit
  have mem : xy s w ∈ W := cover (show (s,w) ∈ A ×ˢ B from ⟨ha ⟨hs.1.le,hs.2⟩,hw⟩)
  rcases mem with safe|u
  · exact safe.2 hit
  exact hs.1.ne' (by simpa [xy] using us u hit)

variable {B : Set ℝ} (fin : B.Finite) (lo : 0 ∈ B) (hi : H ∈ B) (sub : B ⊆ Icc 0 H)
  (op : IsOpen D) (nd : NaturalDevelopment q D f)
  (times : ∀ i : CutGap B, ∃ T > 0, ∀ y ∈ i.interval, FirstReturn D f J y T)

def gapBox (i : CutGap B) : ReturnBox q J :=
  returnBox_of_interval i.lt (times i).choose_spec.1 op nd (times i).choose_spec.2

include fin lo hi sub in
omit [T2Space X] in
theorem regular_flight_covered {y t : ℝ} (hy : y ∈ Ioo 0 H) (good : y ∉ B)
    (tp : 0 < t) (free : ∀ s ∈ Ioc 0 t, f (xy s y) ∉ J) :
    f (xy t y) ∈ ⋃ i, (gapBox op nd times i).region := by
  obtain ⟨i,yi⟩ := mem_iUnion.mp
    (show y ∈ ⋃ i : CutGap B, i.interval by rw [CutGap.cover fin lo hi sub]; exact ⟨hy,good⟩)
  have ret := (times i).choose_spec.2 y yi
  have lt : t < (times i).choose := lt_of_not_ge fun le =>
    free _ ⟨ret.1,le⟩ ret.2.2.2.1
  refine mem_iUnion.mpr ⟨i,xy t (y-i.left),?_,?_⟩
  · change xy t (y-i.left) ∈ flowBox (times i).choose (i.right-i.left)
    change y ∈ Ioo i.left i.right at yi
    simpa [flowBox,xy] using And.intro (And.intro tp lt)
      (And.intro (sub_pos.mpr yi.1) (sub_lt_sub_right yi.2 i.left))
  · change f (xy t (y-i.left) + (i.left : ℂ)*I) = _
    congr 1
    simp [xy]; ring

include fin lo hi sub in
omit [T2Space X] in
theorem swept_closure (cl : IsClosed J)
    (tr : ∀ y ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J → z.re = 0) :
    closure (swept D f J H) ⊆ ⋃ i, closure (gapBox op nd times i).region := by
  let := CutGap.finite fin
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  rintro _ ⟨y,hy,t,tp,seg,free,rfl⟩
  rw [← closure_iUnion_of_finite]
  apply mem_closure_iff_nhds.mpr
  intro U hu
  have ct : Continuous (xy t) := by unfold xy; fun_prop
  have c := (nd.hol.mdifferentiableAt (op.mem_nhds (seg t ⟨tp.le,le_rfl⟩))).continuousAt.comp
    (f := xy t) ct.continuousAt
  have ev : ∀ᶠ w in 𝓝 y, w ∈ Ioo 0 H ∧ f (xy t w) ∈ U ∧
      ∀ s ∈ Ioc 0 t, f (xy s w) ∉ J :=
    (isOpen_Ioo.eventually_mem hy).and ((show ∀ᶠ w in 𝓝 y, f (xy t w) ∈ U from c hu).and
      (stable_flight op nd cl seg free (tr y hy)))
  obtain ⟨w,⟨hw,wu,wf⟩,wb⟩ := ((infinite_of_mem_nhds y ev).sdiff fin).nonempty
  exact ⟨_,wu,regular_flight_covered fin lo hi sub op nd times hw wb tp wf⟩

variable [MeasurableSpace X] [BorelSpace X] (C : StretchAtlas q h pos)

include fin op nd in
theorem cut_lines_null :
    C.sourceArea (f '' (D ∩ Complex.im ⁻¹' B)) = 0 := by
  classical
  let A := D ∩ Complex.im ⁻¹' B
  have null : volume (Complex.im ⁻¹' B) = 0 := by
    have eq : Complex.im ⁻¹' B = measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ B) := by
      ext z
      exact ⟨fun hz => ⟨trivial,hz⟩,fun hz => hz.2⟩
    rw [eq,volume_preserving_equiv_real_prod.measure_preimage
      ((show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ).prod fin.measurableSet).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod,fin.countable.measure_zero volume,mul_zero]
  have ma : MeasurableSet A := op.measurableSet.inter (fin.measurableSet.preimage continuous_im.measurable)
  change C.sourceArea (f '' A) = 0
  rcases A.eq_empty_or_nonempty with e|ne
  · simp [e]
  let _ : Nonempty A := ne.to_subtype
  choose U ou mem ud ju using fun z : A => nd.locally_injective q op z.property.1
  have cov : A ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem _⟩
  obtain ⟨a,ca⟩ := (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover U ou cov
  apply measure_mono_null (t := ⋃ n, f '' (A ∩ U (a n)))
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (ca hz)
    exact mem_iUnion.mpr ⟨n,z,⟨hz,hn⟩,rfl⟩
  apply measure_iUnion_null
  intro n
  rw [C.source_natural (ou _) (nd.mono (ud _)) (ju (a n)) inter_subset_right
    (ma.inter (ou (a n)).measurableSet)]
  exact measure_mono_null (fun z hz => hz.1.2) null

include fin lo hi sub in
theorem swept_ae :
    ∀ᵐ p ∂C.sourceArea, p ∈ swept D f J H → p ∈ ⋃ i, (gapBox op nd times i).region := by
  apply ae_iff.mpr
  apply measure_mono_null _ (cut_lines_null fin op nd C)
  intro p bad
  obtain ⟨⟨y,hy,t,tp,seg,free,rfl⟩,miss⟩ := not_imp.mp bad
  have cut : y ∈ B := by
    by_contra good
    exact miss (regular_flight_covered fin lo hi sub op nd times hy good tp free)
  exact ⟨xy t y,⟨seg t ⟨tp.le,le_rfl⟩,by simpa [xy] using cut⟩,rfl⟩


omit [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] [MeasurableSpace X] [BorelSpace X] in
/-- The connectedness step in the cut surface. It suffices to exclude
the frontier of the closed swept region from the component interior. -/
theorem component_in_closed_sweep {Y W : Set X} (conn : IsPreconnected Y)
    (meet : (Y ∩ W).Nonempty) (boundary : Disjoint Y (frontier (closure W))) :
    closure Y ⊆ closure W := by
  have local_in (x : X) (hx : x ∈ Y) (hw : x ∈ closure W) : x ∈ interior (closure W) := by
    by_contra h
    exact disjoint_left.mp boundary hx ⟨subset_closure hw,h⟩
  obtain ⟨p,hp,pw⟩ := meet
  apply closure_minimal _ isClosed_closure
  apply Subset.trans _ interior_subset
  apply conn.subset_of_closure_inter_subset isOpen_interior
    ⟨p,hp,local_in p hp (subset_closure pw)⟩
  exact fun x hx => local_in x hx.2 (closure_minimal interior_subset isClosed_closure hx.1)

variable [CompactSpace X] [ConnectedSpace X] [IsFiniteMeasure C.sourceArea]
include C in
theorem finite_sweep_cover
    (a : q.area univ = 1) (A : Transversal (opposite q)) {H : ℝ} (hp : 0 < H)
    (bound : ∀ y ∈ Ioo 0 H, -y ∈ Ioo A.l A.r)
    (cl : IsClosed J)
    (start : ∀ y ∈ Ioo 0 H, horizontalDevelopment A (xy 0 y) ∈ J)
    (inj : InjOn (fun y => horizontalDevelopment A (xy 0 y)) (Ioo 0 H))
    (tr : ∀ y ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 y), horizontalDevelopment A z ∈ J ↔ z.re = 0)
    {V : Set X} (vf : V.Finite)
    (interior_hit : ∀ p ∈ J, p ∉ V → ∃ y ∈ Ioo 0 H, horizontalDevelopment A (xy 0 y) = p) :
    ∃ (ι : Type) (_ : Finite ι) (R : ι → ReturnBox q J),
      closure (swept (horizontalDomain A) (horizontalDevelopment A) J H) ⊆
        ⋃ i, closure (R i).region ∧
      (∀ᵐ p ∂C.sourceArea, p ∈ swept (horizontalDomain A) (horizontalDevelopment A) J H →
        p ∈ ⋃ i, (R i).region) := by
  obtain ⟨B,fb,l,r,s,t⟩ := finite_return_intervals C a A hp bound cl start inj tr vf interior_hit
  have o := horizontalDomain_open A
  have n := horizontalDevelopment_natural A
  exact ⟨CutGap B,CutGap.finite fb,gapBox o n t,
    swept_closure fb l r s o n t cl (fun y hy => (tr y hy).mono fun _ e => e.mp),
    swept_ae fb l r s o n t C⟩

end Teichmuller.Hubbard
