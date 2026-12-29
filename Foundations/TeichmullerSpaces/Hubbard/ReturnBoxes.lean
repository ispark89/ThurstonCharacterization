/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.AtlasArea
public import Foundations.TeichmullerSpaces.Hubbard.LongRectangles

/-!
# Natural first-return boxes

Hubbard, vol. 1, Proposition 5.3.4. We allow a union of transverse
intervals, including a seam in each periodic component. A collision
propagates back to the section. The two signs of the overlap map give
respectively duplicate departures and a box traversed in reverse.
-/

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard

variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K L : ℝ} {pos : 0 < K}

def xy (t y : ℝ) : ℂ := t + (y : ℂ) * I

/-- A regular family of trajectories starting on the section and not
hitting it in the open time interval. No injectivity is assumed. -/
structure HorizontalRun (q : QuadraticDifferential P) (J : Set X) where
  T : ℝ
  base : Set ℝ
  D : Set ℂ
  f : ℂ → X
  op : IsOpen D
  nat : NaturalDevelopment q D f
  domain : ∀ y ∈ base, ∀ t ∈ Icc 0 T, xy t y ∈ D
  start : ∀ y ∈ base, f (xy 0 y) ∈ J
  free : ∀ y ∈ base, ∀ t ∈ Ioo 0 T, f (xy t y) ∉ J

namespace HorizontalRun
variable (A B : HorizontalRun q J) {y w a b : ℝ}

private theorem propagate (hy : y ∈ A.base) (hw : w ∈ B.base)
    (ha : a ∈ Ioo 0 A.T) (hb : b ∈ Ioo 0 B.T)
    {s : ℝ} (ss : s^2 = 1)
    (ev : A.f =ᶠ[𝓝 (xy a y)] (B.f ∘ fun z => xy b w + s*(z - xy a y)))
    {r : ℝ} (hr : r ∈ Icc 0 a) (endpt : b - s*r ∈ Icc 0 B.T) :
    A.f =ᶠ[𝓝 (xy (a-r) y)] (B.f ∘ fun z =>
      xy (b-s*r) w + s*(z - xy (a-r) y)) := by
  let τ := fun z : ℂ => xy b w + s*(z - xy a y)
  have act (t : ℝ) : τ (xy (a-t) y) = xy (b-s*t) w := by
    simp [τ,xy]
    ring
  let W := A.D ∩ τ ⁻¹' B.D
  let V := connectedComponentIn W (xy a y)
  have ct : Continuous τ := continuous_const.add (continuous_const.mul
    (continuous_id.sub continuous_const))
  have vo : IsOpen V := (A.op.inter (B.op.preimage ct)).connectedComponentIn
  have vw : V ⊆ W := connectedComponentIn_subset _ _
  let z := fun t : ℝ => xy (a-t) y
  have zk : IsPreconnected (z '' Icc 0 r) :=
    isPreconnected_Icc.image z (by unfold z xy; fun_prop)
  have init : xy a y ∈ z '' Icc 0 r := ⟨0,⟨le_rfl,hr.1⟩,by simp [z]⟩
  have inV : z '' Icc 0 r ⊆ V := by
    apply zk.subset_connectedComponentIn init
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨A.domain y hy _ ⟨sub_nonneg.mpr (ht.2.trans hr.2),by linarith [ha.2,ht.1]⟩,?_⟩
    change τ (xy (a-t) y) ∈ B.D
    rw [act]
    apply B.domain w hw
    rcases sq_eq_one_iff.mp ss with hs|hs <;> constructor <;>
      nlinarith [hb.1,hb.2,ht.1,ht.2,endpt.1,endpt.2]
  have nτ : NaturalDevelopment q (τ ⁻¹' B.D) (B.f ∘ τ) := by
    have sq : (s:ℂ)^2 = 1 := by exact_mod_cast ss
    have he : τ = (fun z : ℂ => (s:ℂ)*(z-(xy a y-s*xy b w))) := by
      funext u
      dsimp [τ]
      linear_combination -xy b w * sq
    rw [he]
    exact B.nat.affine_precomp B.op sq
  have eq : EqOn A.f (B.f ∘ τ) V :=
    holomorphic_eqOn_of_eventuallyEq vo isPreconnected_connectedComponentIn
      (A.nat.hol.mono (vw.trans inter_subset_left)) (nτ.hol.mono (vw.trans inter_subset_right))
      (inV init) ev
  have mem : xy (a-r) y ∈ V := inV ⟨r,⟨hr.1,le_rfl⟩,rfl⟩
  filter_upwards [vo.mem_nhds mem] with u hu
  rw [eq hu]
  simp only [Function.comp_apply]
  congr 1
  simp [τ,xy]
  ring

/-- A collision in the positive direction identifies the two departures.
In the negative direction the sum of the times is at least the length of
the second run. If the latter ends on the section, the germs at the two
ends coincide after reversing direction. -/
theorem collision (hy : y ∈ A.base) (hw : w ∈ B.base)
    (ha : a ∈ Ioo 0 A.T) (hb : b ∈ Ioo 0 B.T)
    (hit : A.f (xy a y) = B.f (xy b w)) :
    (a = b ∧ A.f =ᶠ[𝓝 (xy 0 y)] (B.f ∘ fun z => xy 0 w + (z - xy 0 y))) ∨
    (B.T ≤ a+b ∧ (B.f (xy B.T w) ∈ J →
      A.f =ᶠ[𝓝 (xy 0 y)] (B.f ∘ fun z => xy B.T w - (z - xy 0 y)))) := by
  obtain ⟨s,ss,ev⟩ := A.nat.match_germs B.nat A.op B.op
    (A.domain _ hy _ (Ioo_subset_Icc_self ha)) (B.domain _ hw _ (Ioo_subset_Icc_self hb)) hit
  rcases sq_eq_one_iff.mp ss with rfl|rfl
  · left
    let t := min a b
    have ht : t ∈ Icc 0 a := ⟨le_min ha.1.le hb.1.le,min_le_left _ _⟩
    have he : b - 1*t ∈ Icc 0 B.T := by
      rw [one_mul]
      exact ⟨sub_nonneg.mpr (min_le_right _ _),by linarith [ht.1,hb.2]⟩
    have germ := A.propagate B hy hw ha hb (s := 1) (by simp)
      (by simpa using ev) ht he
    have e := germ.eq_of_nhds
    simp only [Function.comp_apply,sub_self,mul_zero,add_zero,one_mul] at e
    rcases lt_trichotomy a b with h|h|h
    · simp only [t,min_eq_left h.le,sub_self] at e
      exact (B.free w hw _ ⟨by linarith,by linarith [ha.1,hb.2]⟩ (e ▸ A.start y hy :
        B.f (xy (b-a) w) ∈ J)).elim
    · refine ⟨h,?_⟩
      simpa [t,h] using germ
    · simp only [t,min_eq_right h.le,sub_self] at e
      exact (A.free y hy (a-b) ⟨by linarith,by linarith [hb.1,ha.2]⟩
        (e.symm ▸ B.start w hw)).elim
  · right
    let t := min a (B.T-b)
    have ht : t ∈ Icc 0 a := ⟨le_min ha.1.le (sub_nonneg.mpr hb.2.le),min_le_left _ _⟩
    have he : b - (-1)*t ∈ Icc 0 B.T := by
      have h : t ≤ B.T-b := min_le_right _ _
      constructor <;> linarith [ht.1,hb.1]
    have germ := A.propagate B hy hw ha hb (s := -1) (by norm_num)
      (by simpa using ev) ht he
    simp only [neg_one_mul,sub_neg_eq_add,ofReal_neg,ofReal_one,← sub_eq_add_neg] at germ
    have e := germ.eq_of_nhds
    simp only [Function.comp_apply,sub_self,sub_zero] at e
    rcases lt_trichotomy (a+b) B.T with h|h|h
    · simp only [t,min_eq_left (show a ≤ B.T-b by linarith),sub_self] at e
      exact (B.free w hw (b+a) ⟨by linarith [ha.1,hb.1],by linarith⟩ (e ▸ A.start y hy)).elim
    · refine ⟨h.ge,fun _ => ?_⟩
      simpa only [t,min_eq_left (show a ≤ B.T-b by linarith),sub_self,
        show b + a = B.T by linarith] using germ
    · refine ⟨h.le,fun back => ?_⟩
      simp only [t,min_eq_right (show B.T-b ≤ a by linarith),add_sub_cancel] at e
      exact (A.free y hy (a-(B.T-b)) ⟨by linarith,by linarith [ha.2,hb.2]⟩
        (e.symm ▸ back)).elim

end HorizontalRun

/-- The open rectangle before the two ends are attached. -/
def flowBox (T H : ℝ) := {z : ℂ | z.re ∈ Ioo 0 T ∧ z.im ∈ Ioo 0 H}

theorem flowBox_open (T H : ℝ) : IsOpen (flowBox T H) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem xy_coords (p : ℝ × ℝ) : measurableEquivRealProd.symm p = xy p.1 p.2 := by
  apply Complex.ext <;> simp [xy]

/-- Both ends lie on the section. For a periodic piece we require that
the seam is identified pointwise. -/
structure ReturnBox (q : QuadraticDifferential P) (J : Set X) extends HorizontalRun q J where
  H : ℝ
  height : 0 < H
  length : 0 < T
  interval : base = Ioo 0 H
  back : ∀ y ∈ base, f (xy T y) ∈ J
  cylinder : Bool
  seam : cylinder = true → ∀ y ∈ base, f (xy 0 y) = f (xy T y)

namespace ReturnBox
variable (A : ReturnBox q J)

def region := A.f '' flowBox A.T A.H

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem domain_sub : flowBox A.T A.H ⊆ A.D := by
  intro z hz
  have h := A.domain z.im (A.interval.symm ▸ hz.2) z.re (Ioo_subset_Icc_self hz.1)
  rwa [show xy z.re z.im = z from re_add_im _] at h

open Classical in
/-- Extend the chart measurably off its domain, retaining its actual
values on both ends of every trajectory. -/
def placement := A.D.piecewise A.f (fun _ => A.f 0)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem placed {z : ℂ} (hz : z ∈ A.D) : A.placement z = A.f z := by
  simp [placement,hz]

end ReturnBox

/-- Initial intervals partition the chosen departures. Of the two orientations
of any strip, keep only one. This last condition is tested on germs at the
section, with no condition on the interior overlaps. -/
structure ReturnFamily (q : QuadraticDifferential P) (J : Set X) where
  ι : Type
  [finite : Fintype ι]
  box : ι → ReturnBox q J
  departure : ∀ i j y w, y ∈ (box i).base → w ∈ (box j).base →
    (box i).f =ᶠ[𝓝 (xy 0 y)] ((box j).f ∘ fun z => xy 0 w + (z - xy 0 y)) → i = j ∧ y = w
  oriented : ∀ i j y w, y ∈ (box i).base → w ∈ (box j).base →
    ¬ (box i).f =ᶠ[𝓝 (xy 0 y)] ((box j).f ∘ fun z => xy (box j).T w - (z - xy 0 y))

attribute [instance] ReturnFamily.finite

namespace ReturnFamily
variable (R : ReturnFamily q J)

theorem unique {i j : R.ι} {z u : ℂ}
    (sz : z ∈ flowBox (R.box i).T (R.box i).H)
    (su : u ∈ flowBox (R.box j).T (R.box j).H)
    (eq : (R.box i).f z = (R.box j).f u) : i = j ∧ z = u := by
  have hy : z.im ∈ (R.box i).base := by rw [(R.box i).interval]; exact sz.2
  have hw : u.im ∈ (R.box j).base := by rw [(R.box j).interval]; exact su.2
  have e : (R.box i).f (xy z.re z.im) = (R.box j).f (xy u.re u.im) := by
    simpa [xy,re_add_im] using eq
  rcases (R.box i).collision (R.box j).toHorizontalRun hy hw sz.1 su.1 e with ⟨er,m⟩|⟨_,rev⟩
  · obtain ⟨ij,ei⟩ := R.departure i j _ _ hy hw m
    exact ⟨ij,Complex.ext er ei⟩
  · exact (R.oriented i j _ _ hy hw (rev ((R.box j).back _ hw))).elim

theorem injective (i : R.ι) :
    InjOn (R.box i).f (flowBox (R.box i).T (R.box i).H) :=
  fun _ hz _ hu e => (R.unique hz hu e).2

theorem separate : Pairwise fun i j => Disjoint (R.box i).region (R.box j).region := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,e⟩
  exact ne (R.unique hz hu e.symm).1

variable [MeasurableSpace X] [BorelSpace X] (C : StretchAtlas q h pos)

theorem measurable (i : R.ι) : MeasurableSet (R.box i).region :=
  (flowBox_open _ _).measurableSet.image_of_continuousOn_injOn
    ((R.box i).nat.hol.continuousOn.mono (R.box i).domain_sub) (R.injective i)

theorem preserving (i : R.ι) :
    MeasurePreserving (R.box i).placement
      (volume.restrict (flowBox (R.box i).T (R.box i).H))
      (C.sourceArea.restrict (R.box i).region) := by
  classical
  let A := R.box i
  let U := flowBox A.T A.H
  have m : Measurable A.placement :=
    A.nat.hol.continuousOn.measurable_piecewise continuousOn_const A.op.measurableSet
  have eq : EqOn A.placement A.f U := fun _ hz => A.placed (A.domain_sub hz)
  have inj : InjOn A.placement U := (R.injective i).congr eq.symm
  have nat : NaturalDevelopment q U A.placement := by
    have op := flowBox_open A.T A.H
    refine ⟨?_,?_,?_⟩
    · exact (A.nat.hol.mono A.domain_sub).congr eq
    · intro z hz
      rw [eq hz]
      exact A.nat.avoids z (A.domain_sub hz)
    · intro z hz e he
      have germ : A.placement =ᶠ[𝓝 z] A.f := eq.eventuallyEq_of_mem (op.mem_nhds hz)
      rw [eq hz] at he ⊢
      rw [(germ.fun_comp e.val).deriv_eq]
      exact A.nat.unit _ (A.domain_sub hz) _ he
  refine ⟨m,Measure.ext (fun s hs => ?_)⟩
  change ((volume.restrict U).map A.placement) s = (C.sourceArea.restrict (A.f '' U)) s
  rw [Measure.map_apply m hs,Measure.restrict_apply (hs.preimage m),
    Measure.restrict_apply hs,← eq.image_eq,← image_preimage_inter]
  exact (C.source_natural (flowBox_open _ _) nat inj inter_subset_right
    ((hs.preimage m).inter (flowBox_open _ _).measurableSet)).symm

/-- Exact Lebesgue parametrization in the real product coordinates used
by the horizontal Fubini estimate. -/
def strip (i : R.ι) : StripChart C.sourceArea where
  piece := (R.box i).region
  length := (R.box i).T
  height := (R.box i).H
  length_pos := (R.box i).length
  height_pos := (R.box i).height
  cylinder := (R.box i).cylinder
  coord := (R.box i).placement ∘ measurableEquivRealProd.symm
  inj := by
    intro u hu v hv e
    have ju : measurableEquivRealProd.symm u ∈ flowBox (R.box i).T (R.box i).H := hu
    have jv : measurableEquivRealProd.symm v ∈ flowBox (R.box i).T (R.box i).H := hv
    apply measurableEquivRealProd.symm.injective
    apply R.injective i ju jv
    rwa [Function.comp_apply,Function.comp_apply,
      (R.box i).placed ((R.box i).domain_sub ju),(R.box i).placed ((R.box i).domain_sub jv)] at e
  seam := by
    intro hc y hy
    let A := R.box i
    have by' : y ∈ A.base := by rw [A.interval]; exact hy
    simp only [Function.comp_apply,xy_coords]
    rw [A.placed (A.domain _ by' _ ⟨le_rfl,A.length.le⟩),
      A.placed (A.domain _ by' _ ⟨A.length.le,le_rfl⟩)]
    exact A.seam hc y by'
  mp := by
    rw [Measure.prod_restrict]
    exact (R.preserving C i).comp
      ((volume_preserving_equiv_real_prod.symm measurableEquivRealProd).restrict_preimage
        (flowBox_open (R.box i).T (R.box i).H).measurableSet)

/-- Assemble the finite measured decomposition. Only coverage and the
lower bound on the return times remain to be supplied geometrically. -/
def decomposition (cover : (⋃ i, (R.box i).region) =ᵐ[C.sourceArea] univ)
    (long : ∀ i, (R.box i).cylinder = false → L ≤ (R.box i).T) :
    LongDecomposition C.sourceArea L where
  ι := R.ι
  chart := R.strip C
  measurable := fun i => (R.measurable i).nullMeasurableSet
  disjoint := fun _ _ ne => (R.separate ne).aedisjoint
  cover := cover
  long := long

end ReturnFamily

variable [MeasurableSpace X] [BorelSpace X] (C : StretchAtlas q h pos)

/-- A development need only be injective on the measured set being packed.
Disjointize countably many small univalent neighborhoods first. -/
theorem StretchAtlas.source_natural_injOn {D A : Set ℂ} {f : ℂ → X}
    (op : IsOpen D) (nat : NaturalDevelopment q D f)
    (sub : A ⊆ D) (ma : MeasurableSet A) (inj : InjOn f A) :
    C.sourceArea (f '' A) = volume A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  let _ : Nonempty A := ne.to_subtype
  choose U ou mem ud ju using fun z : A => nat.locally_injective q op (sub z.property)
  have cov : A ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem _⟩
  obtain ⟨a,ca⟩ := (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover U ou cov
  let S (n : ℕ) := A ∩ U (a n)
  let V := disjointed S
  have vsub (n : ℕ) : V n ⊆ S n := disjointed_subset S n
  have vm (n : ℕ) : MeasurableSet (V n) :=
    MeasurableSet.disjointed (fun i => ma.inter (ou (a i)).measurableSet) n
  have va (n : ℕ) : V n ⊆ A := (vsub n).trans inter_subset_left
  have eq : (⋃ i, V i) = A := by
    unfold V
    rw [iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset (fun _ => inter_subset_left))
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ca hz)
    exact mem_iUnion.mpr ⟨i,hz,hi⟩
  have dis : Pairwise fun i j => Disjoint (f '' V i) (f '' V j) :=
    fun i j h => Disjoint.image (disjoint_disjointed S h) inj (va i) (va j)
  have mf (i : ℕ) : MeasurableSet (f '' V i) :=
    (vm i).image_of_continuousOn_injOn (nat.hol.continuousOn.mono ((va i).trans sub))
      (inj.mono (va i))
  rw [← eq,image_iUnion,measure_iUnion dis mf,measure_iUnion (disjoint_disjointed S) vm]
  exact tsum_congr (fun i => C.source_natural (ou _) (nat.mono (ud _)) (ju (a i))
    ((vsub i).trans inter_subset_right) (vm i))

namespace HorizontalRun

omit [MeasurableSpace X] [BorelSpace X] in
/-- With only a one-sided no-hit hypothesis, the first half of the flight
is injective. A reversing collision there would hit the section strictly
before the allotted time. -/
theorem half_injective (A : HorizontalRun q J)
    (inj : InjOn (fun y => A.f (xy 0 y)) A.base) :
    InjOn A.f {z | z.re ∈ Ioo 0 (A.T / 2) ∧ z.im ∈ A.base} := by
  intro z hz u hu eq
  have za : z.re ∈ Ioo 0 A.T := ⟨hz.1.1,by linarith [hz.1.1,hz.1.2]⟩
  have ua : u.re ∈ Ioo 0 A.T := ⟨hu.1.1,by linarith [hu.1.1,hu.1.2]⟩
  have m : A.f (xy z.re z.im) = A.f (xy u.re u.im) := by simpa [xy,re_add_im] using eq
  rcases A.collision A hz.2 hu.2 za ua m with ⟨e,germ⟩|⟨late,_⟩
  · apply Complex.ext e
    apply inj hz.2 hu.2
    simpa using germ.eq_of_nhds
  · linarith [hz.1.2,hu.1.2]

/-- A quantitative bound for a measurable set of starting points that
have not hit the section up to time T. -/
theorem packing (A : HorizontalRun q J)
    (inj : InjOn (fun y => A.f (xy 0 y)) A.base) (m : MeasurableSet A.base) :
    ENNReal.ofReal (A.T/2) * volume A.base ≤ C.sourceArea univ := by
  let S := Ioo (0:ℝ) (A.T/2) ×ˢ A.base
  let B := measurableEquivRealProd ⁻¹' S
  have ms : MeasurableSet S := measurableSet_Ioo.prod m
  have mb : MeasurableSet B := ms.preimage measurableEquivRealProd.measurable
  have sub : B ⊆ A.D := by
    intro z hz
    change z.re ∈ Ioo 0 (A.T/2) ∧ z.im ∈ A.base at hz
    have le : z.re ≤ A.T := by linarith [hz.1.1,hz.1.2]
    simpa [xy,re_add_im] using A.domain z.im hz.2 z.re ⟨hz.1.1.le,le⟩
  have area : volume B = ENNReal.ofReal (A.T/2) * volume A.base := by
    rw [show volume B = volume S from
      volume_preserving_equiv_real_prod.measure_preimage ms.nullMeasurableSet]
    change (volume.prod volume) S = _
    rw [show S = _ from rfl,Measure.prod_prod,Real.volume_Ioo,sub_zero]
  rw [← area,← C.source_natural_injOn A.op A.nat sub mb (A.half_injective inj)]
  exact measure_mono (subset_univ _)

end HorizontalRun

private theorem measurable_all_positive (U : Set ℂ) (op : IsOpen U) :
    MeasurableSet {y : ℝ | ∀ t : ℝ, 0 < t → xy t y ∈ U} := by
  let S (n m : ℕ) := {y : ℝ | ∀ t ∈ Icc (1/((n:ℝ)+1)) (m:ℝ), xy t y ∈ U}
  have all (n m : ℕ) : IsOpen (S n m) := by
    let f : ℝ × ℝ → ℂ := fun p => xy p.1 p.2
    have ct : Continuous f := by unfold f xy; fun_prop
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have sub : Icc (1/((n:ℝ)+1)) (m:ℝ) ×ˢ ({y} : Set ℝ) ⊆ f ⁻¹' U := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      change z = y at hz
      subst z
      exact hy t ht
    obtain ⟨u,v,_,ov,su,sv,h⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
      (op.preimage ct) sub
    exact mem_of_superset (ov.mem_nhds (sv (mem_singleton y))) (fun z hz t ht =>
      h (show (t,z) ∈ u ×ˢ v from ⟨su ht,hz⟩))
  have eq : {y : ℝ | ∀ t : ℝ, 0 < t → xy t y ∈ U} = ⋂ n, ⋂ m, S n m := by
    ext y
    rw [mem_iInter₂]
    constructor
    · intro hy n m t ht
      exact hy t (lt_of_lt_of_le (by positivity) ht.1)
    · intro hy t ht
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht
      obtain ⟨m,hm⟩ := exists_nat_gt t
      exact hy n m t ⟨hn.le,hm.le⟩
  rw [eq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => (all n m).measurableSet

/-- In a regular continuation from an injectively parametrized transverse
interval, almost every trajectory either ceases to be defined in the chart
or hits the closed section again. No recurrence hypothesis is used. -/
theorem ae_return_of_continuation [IsFiniteMeasure C.sourceArea]
    {D : Set ℂ} {f : ℂ → X} {H : ℝ} (op : IsOpen D) (nat : NaturalDevelopment q D f)
    (closed : IsClosed J) (onD : ∀ y ∈ Ioo 0 H, xy 0 y ∈ D)
    (start : ∀ y ∈ Ioo 0 H, f (xy 0 y) ∈ J)
    (inj : InjOn (fun y => f (xy 0 y)) (Ioo 0 H)) :
    ∀ᵐ y ∂volume.restrict (Ioo 0 H), (∀ t : ℝ, 0 < t → xy t y ∈ D) →
      ∃ t : ℝ, 0 < t ∧ f (xy t y) ∈ J := by
  let U := D ∩ f ⁻¹' Jᶜ
  have ou : IsOpen U := nat.hol.continuousOn.isOpen_inter_preimage op closed.isOpen_compl
  let S := Ioo 0 H ∩ {y : ℝ | ∀ t : ℝ, 0 < t → xy t y ∈ U}
  have ms : MeasurableSet S := measurableSet_Ioo.inter (measurable_all_positive U ou)
  have finite : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (show volume (Ioo (0 : ℝ) H) ≠ ⊤ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  have pack (T : ℝ) : ENNReal.ofReal (T/2) * volume S ≤ C.sourceArea univ := by
    let A : HorizontalRun q J := {
      T := T
      base := S
      D := D
      f := f
      op := op
      nat := nat
      domain := by
        intro y hy t ht
        rcases ht.1.eq_or_lt with ht|ht
        · rw [← ht]; exact onD y hy.1
        exact (hy.2 t ht).1
      start := fun y hy => start y hy.1
      free := fun y hy t ht => (hy.2 t ht.1).2
    }
    exact A.packing C (inj.mono inter_subset_left) ms
  have zero : volume S = 0 := by
    by_contra ne
    let r := (volume S).toReal
    have rp : 0 < r := ENNReal.toReal_pos ne finite
    let M := (C.sourceArea univ).toReal
    have mn : 0 ≤ M := ENNReal.toReal_nonneg
    have high := ENNReal.toReal_mono (measure_ne_top C.sourceArea univ) (pack (2*(M/r + 1)))
    rw [ENNReal.toReal_mul,mul_div_cancel_left₀ _ two_ne_zero,
      ENNReal.toReal_ofReal (by positivity)] at high
    change (M/r + 1)*r ≤ M at high
    rw [add_mul,div_mul_cancel₀ _ rp.ne',one_mul] at high
    linarith
  rw [ae_restrict_iff' measurableSet_Ioo]
  apply ae_iff.mpr
  refine measure_mono_null ?_ zero
  intro y hy
  obtain ⟨inI,hbad⟩ := not_imp.mp hy
  obtain ⟨full,miss⟩ := not_imp.mp hbad
  exact ⟨inI,fun t ht => ⟨full t ht,fun hit => miss ⟨t,ht,hit⟩⟩⟩

/-- For an actual local transversal, recurrence yields a least positive
return time, provided the ray is regular for all positive times. -/
theorem ae_first_return [IsFiniteMeasure C.sourceArea]
    {D : Set ℂ} {f : ℂ → X} {H : ℝ} (op : IsOpen D) (nat : NaturalDevelopment q D f)
    (closed : IsClosed J) (onD : ∀ y ∈ Ioo 0 H, xy 0 y ∈ D)
    (start : ∀ y ∈ Ioo 0 H, f (xy 0 y) ∈ J)
    (inj : InjOn (fun y => f (xy 0 y)) (Ioo 0 H))
    (transverse : ∀ y ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J → z.re = 0) :
    ∀ᵐ y ∂volume.restrict (Ioo 0 H), (∀ t : ℝ, 0 < t → xy t y ∈ D) →
      ∃ T : ℝ, 0 < T ∧ f (xy T y) ∈ J ∧ ∀ t ∈ Ioo 0 T, f (xy t y) ∉ J := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_return_of_continuation C op nat closed onD start inj] with y hy hit
  intro full
  obtain ⟨b,hb,atb⟩ := hit full
  let z := fun t : ℝ => xy t y
  have ct : Continuous z := by unfold z xy; fun_prop
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), f (z t) ∈ J → t = 0 := by
    filter_upwards [ct.continuousAt.eventually (transverse y hy)] with t ht h
    simpa [z,xy] using ht h
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp near
  have gap (t : ℝ) (ht : 0 < t) (h : f (z t) ∈ J) : r ≤ t := by
    by_contra! lt
    exact ht.ne' (ball (y := t) (by simpa [Real.dist_eq,abs_of_pos ht] using lt) h)
  let A := Icc r b ∩ (f ∘ z) ⁻¹' J
  have co : ContinuousOn (f ∘ z) (Icc r b) :=
    nat.hol.continuousOn.comp ct.continuousOn (fun _ ht => full _ (hr.trans_le ht.1))
  have cl : IsClosed A := co.preimage_isClosed_of_isClosed isClosed_Icc closed
  have ca : IsCompact A := isCompact_Icc.of_isClosed_subset cl inter_subset_left
  obtain ⟨T,mem,least⟩ := ca.exists_isLeast ⟨b,⟨gap b hb atb,le_rfl⟩,atb⟩
  refine ⟨T,hr.trans_le mem.1.1,mem.2,fun t ht bad => ?_⟩
  exact ht.2.not_ge (least (show t ∈ A from ⟨⟨gap t ht.1 bad,ht.2.le.trans mem.1.2⟩,bad⟩))

/-- Lower bound on the time between two meetings with a section, with
the origin of the time coordinate left arbitrary. -/
def SectionGap (q : QuadraticDifferential P) (J : Set X) (L : ℝ) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
    ∀ (a b y : ℝ), a < b → (∀ t ∈ Icc a b, xy t y ∈ D) →
      f (xy a y) ∈ J → f (xy b y) ∈ J → L ≤ b-a

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X] in
/-- Hubbard's shrinking step. On the larger section, first returns move
the transverse coordinate by at least `d`. A subinterval of diameter
strictly less than `d` must skip one return, doubling the time bound. -/
theorem SectionGap.double (gap : SectionGap q J L)
    {S : Set X} (sub : S ⊆ J) (u : X → ℝ) {d : ℝ}
    (small : ∀ x ∈ S, ∀ z ∈ S, |u x - u z| < d)
    (moves : ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
      ∀ (a b y : ℝ), a < b → (∀ t ∈ Icc a b, xy t y ∈ D) →
        f (xy a y) ∈ J → f (xy b y) ∈ J → (∀ t ∈ Ioo a b, f (xy t y) ∉ J) →
        d ≤ |u (f (xy a y)) - u (f (xy b y))|) :
    SectionGap q S (2*L) := by
  intro D f op nat a b y ab seg ha hb
  have mid : ∃ t ∈ Ioo a b, f (xy t y) ∈ J := by
    by_contra! miss
    exact (small _ ha _ hb).not_ge (moves op nat a b y ab seg (sub ha) (sub hb) miss)
  obtain ⟨t,ht,hit⟩ := mid
  have l := gap op nat a t y ht.1 (fun r hr => seg r ⟨hr.1,hr.2.trans ht.2.le⟩) (sub ha) hit
  have r := gap op nat t b y ht.2 (fun r hr => seg r ⟨ht.1.le.trans hr.1,hr.2⟩) hit (sub hb)
  linarith

/-- The time gap is required only on the nonperiodic section. Additional
seams can be included in the family for the cylindrical components. -/
def ReturnFamily.of_section_gap (R : ReturnFamily q J)
    (cover : (⋃ i, (R.box i).region) =ᵐ[C.sourceArea] univ)
    {S : Set X} (gap : SectionGap q S L)
    (ends : ∀ i, (R.box i).cylinder = false → ∀ y ∈ (R.box i).base,
      (R.box i).f (xy 0 y) ∈ S ∧ (R.box i).f (xy (R.box i).T y) ∈ S) :
    LongDecomposition C.sourceArea L := by
  apply R.decomposition C cover
  intro i hc
  let A := R.box i
  obtain ⟨y,hy⟩ := exists_between A.height
  have mem : y ∈ A.base := by rw [A.interval]; exact hy
  obtain ⟨a,b⟩ := ends i hc y mem
  simpa using gap A.op A.nat 0 A.T y A.length (A.domain y mem) a b

end Teichmuller.Hubbard
