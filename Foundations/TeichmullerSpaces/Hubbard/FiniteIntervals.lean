/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ReturnIntervals

/-! Cutting a compact transversal at a finite set and passing from the
local return-time lemma to genuine natural rectangles. -/

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard

/-- Two successive cuts in a finite cut set. -/
def CutGap (C : Set ℝ) :=
  {p : C × C // (p.1 : ℝ) < (p.2 : ℝ) ∧ Disjoint (Ioo (p.1 : ℝ) (p.2 : ℝ)) C}

namespace CutGap
variable {C : Set ℝ}
def left (i : CutGap C) : ℝ := i.val.1
def right (i : CutGap C) : ℝ := i.val.2
def interval (i : CutGap C) : Set ℝ := Ioo i.left i.right

theorem lt (i : CutGap C) : i.left < i.right := i.property.1
theorem disjoint_cuts (i : CutGap C) : Disjoint i.interval C := i.property.2
theorem left_mem (i : CutGap C) : i.left ∈ C := i.val.1.property
theorem right_mem (i : CutGap C) : i.right ∈ C := i.val.2.property

theorem pairwise : Pairwise (fun i j : CutGap C => Disjoint i.interval j.interval) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x hx hy
  have iljl : i.left = j.left := by
    rcases lt_trichotomy i.left j.left with h|h|h
    · exact (disjoint_left.mp i.disjoint_cuts ⟨h,hy.1.trans hx.2⟩ j.left_mem).elim
    · exact h
    · exact (disjoint_left.mp j.disjoint_cuts ⟨h,hx.1.trans hy.2⟩ i.left_mem).elim
  have irjr : i.right = j.right := by
    rcases lt_trichotomy i.right j.right with h|h|h
    · exact (disjoint_left.mp j.disjoint_cuts ⟨hy.1.trans hx.2,h⟩ i.right_mem).elim
    · exact h
    · exact (disjoint_left.mp i.disjoint_cuts ⟨hx.1.trans hy.2,h⟩ j.right_mem).elim
  apply ne
  apply Subtype.ext
  exact Prod.ext (Subtype.ext iljl) (Subtype.ext irjr)

theorem finite (fin : C.Finite) : Finite (CutGap C) := by
  let : Finite C := fin.to_subtype
  unfold CutGap
  infer_instance

theorem cover {H : ℝ} (fin : C.Finite) (low : 0 ∈ C) (high : H ∈ C)
    (sub : C ⊆ Icc 0 H) : (⋃ i : CutGap C, i.interval) = Ioo 0 H \ C := by
  ext y
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨⟨(sub i.left_mem).1.trans_lt hi.1,hi.2.trans_le (sub i.right_mem).2⟩,
      fun hc => disjoint_left.mp i.disjoint_cuts hi hc⟩
  · rintro ⟨hy,hc⟩
    obtain ⟨a,ha,amax⟩ := (fin.inter_of_left (Iic y)).isCompact.exists_isGreatest
      ⟨0,low,hy.1.le⟩
    obtain ⟨b,hb,bmin⟩ := (fin.inter_of_left (Ici y)).isCompact.exists_isLeast
      ⟨H,high,hy.2.le⟩
    have ay : a < y := lt_of_le_of_ne ha.2 (fun e => hc (e ▸ ha.1))
    have yb : y < b := lt_of_le_of_ne hb.2 (fun e => hc (e.symm ▸ hb.1))
    let i : CutGap C := ⟨(⟨a,ha.1⟩,⟨b,hb.1⟩),ay.trans yb,by
      apply disjoint_left.mpr
      intro z hz hzc
      rcases le_total z y with h|h
      · exact hz.1.not_ge (amax ⟨hzc,h⟩)
      · exact hz.2.not_ge (bmin ⟨hzc,h⟩)⟩
    exact mem_iUnion.mpr ⟨i,ay,yb⟩

theorem ae_cover {H : ℝ} (fin : C.Finite) (lo : 0 ∈ C) (hi : H ∈ C)
    (sub : C ⊆ Icc 0 H) :
    (⋃ i : CutGap C, i.interval) =ᵐ[volume.restrict (Ioo 0 H)] univ := by
  rw [cover fin lo hi sub]
  have null : ∀ᵐ y ∂volume, y ∉ C := by
    apply ae_iff.mpr
    rw [show {a | ¬a ∉ C} = C by ext a; simp]
    exact fin.countable.measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (μ := volume) (s := Ioo (0:ℝ) H) null] with y hy hn
  exact ⟨fun _ => trivial,fun _ => ⟨hy,hn⟩⟩

end CutGap

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P J : Set X} {q : QuadraticDifferential P}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Locally constant return times are constant on an entire gap between
cuts. This is applied to both orientations of a transversal. -/
theorem constant_return_on_interval {D : Set ℂ} {f : ℂ → X} {a b : ℝ}
    (ab : a < b) (op : IsOpen D) (nat : NaturalDevelopment q D f) (cl : IsClosed J)
    (returns : ∀ y ∈ Ioo a b, ∃ T, FirstReturn D f J y T ∧
      (∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J ↔ z.re = 0) ∧
      (∀ᶠ z in 𝓝 (xy T y), f z ∈ J ↔ z.re = T)) :
    ∃ T > 0, ∀ y ∈ Ioo a b, FirstReturn D f J y T := by
  classical
  let t : Ioo a b → ℝ := fun y => (returns y y.property).choose
  have spec (y : Ioo a b) := (returns y y.property).choose_spec
  have loc : IsLocallyConstant t := (IsLocallyConstant.iff_eventually_eq _).mpr (fun y => by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually
      ((spec y).1.stable op nat cl (spec y).2.1 (spec y).2.2)] with w hw
    exact (spec w).1.unique hw)
  let : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨y,hy⟩ := exists_between ab
  let v : Ioo a b := ⟨y,hy⟩
  refine ⟨t v,(spec v).1.1,fun w hw => ?_⟩
  let u : Ioo a b := ⟨w,hw⟩
  have eq := loc.apply_eq_of_preconnectedSpace u v
  exact eq ▸ (spec u).1

/-- Translate a gap to start at transverse coordinate zero, producing the
actual return box used in the area argument. -/
def returnBox_of_interval {D : Set ℂ} {f : ℂ → X} {a b T : ℝ}
    (ab : a < b) (tp : 0 < T) (op : IsOpen D) (nat : NaturalDevelopment q D f)
    (returns : ∀ y ∈ Ioo a b, FirstReturn D f J y T) : ReturnBox q J := by
  let τ := fun z : ℂ => z + (a:ℂ)*I
  have ct : Continuous τ := by unfold τ; fun_prop
  have e (t y : ℝ) : τ (xy t y) = xy t (y+a) := by
    simp [τ,xy]; ring
  have nτ : NaturalDevelopment q (τ ⁻¹' D) (f ∘ τ) := by
    have eq : τ = fun z => (1:ℂ)*(z-(-(a:ℂ)*I)) := by funext z; simp [τ,sub_eq_add_neg]
    rw [eq]
    exact nat.affine_precomp op (by norm_num)
  have mem (y : ℝ) (hy : y ∈ Ioo 0 (b-a)) : y+a ∈ Ioo a b :=
    ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact {
    T := T
    H := b-a
    height := sub_pos.mpr ab
    length := tp
    base := Ioo 0 (b-a)
    interval := rfl
    D := τ ⁻¹' D
    op := op.preimage ct
    f := f ∘ τ
    nat := nτ
    domain := by
      intro y hy t ht
      change τ (xy t y) ∈ D
      rw [e]
      exact (returns _ (mem y hy)).2.1 t ht
    start := by
      intro y hy
      simp only [Function.comp_apply,e]
      exact (returns _ (mem y hy)).2.2.1
    free := by
      intro y hy t ht
      simp only [Function.comp_apply,e]
      exact (returns _ (mem y hy)).2.2.2.2 t ht
    back := by
      intro y hy
      simp only [Function.comp_apply,e]
      exact (returns _ (mem y hy)).2.2.2.1
    cylinder := false
    seam := by simp
  }

end Teichmuller.Hubbard
