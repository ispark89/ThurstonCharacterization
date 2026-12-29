/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.AreaTransfer
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
/-! # Measuring a comparison map in quadratic differential coordinates
Compute speed and Jacobian on an arbitrary finite cover, using measurable
choices of square roots. On overlaps both numbers agree wherever the
differential is defined and both densities are regular. -/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g : X ≃ₜ Z}

def root (d : ℂ) := (-d) ^ (1/2 : ℂ)

theorem sq_root (d : ℂ) : (root d)^2 = -d := by
  rw [root,← Complex.cpow_mul_nat]
  norm_num

theorem jac_scale_comp (u : ℂ) (T : ℂ →L[ℝ] ℂ) :
    jac ((scale u).comp T) = jac T * ‖u‖^2 := by
  rw [← jac_comp_scale, ← det_eq_jac, ← det_eq_jac]
  exact (LinearMap.det_comp (scale u).toLinearMap T.toLinearMap).trans
    ((mul_comm _ _).trans (LinearMap.det_comp T.toLinearMap (scale u).toLinearMap).symm)

abbrev rep (g : X ≃ₜ Z) (x : X) (y : Z) :=
  chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm
abbrev frame (q : QuadraticDifferential P) (g : X ≃ₜ Z) (x : X) (y : Z) (z : ℂ) :=
  (fderiv ℝ (rep g x y) z).comp (scale (root (coeff q x z))⁻¹)
def quantities (q : QuadraticDifferential P) (g : X ≃ₜ Z) (r : Z → ℂ → ℝ)
    (x : X) (y : Z) (v : X) : ℝ × ℝ :=
  let T := frame q g x y (chartAt ℂ x v)
  let a := r y (chartAt ℂ y (g v))
  (a * ‖T 1‖, a ^ 2 * jac T)

omit [IsManifold 𝓘(ℂ) ω X] in
theorem measurable_coeff {P : Set X} (fin : P.Finite) (q : QuadraticDifferential P) (x : X) :
    Measurable (coeff q x) := by
  classical
  let a := chartAt ℂ x
  let e : Coordinate X := ⟨a,chart_mem_atlas _ _⟩
  let D := a.target ∩ a.symm ⁻¹' Pᶜ
  have op : IsOpen D := a.symm.continuousOn.isOpen_inter_preimage a.open_target
    fin.isClosed.isOpen_compl
  have co : ContinuousOn (coeff q x) D :=
    fun z hz => (q.analytic e z hz.1 hz.2).continuousAt.continuousWithinAt
  have eq : D.piecewise (coeff q x) (fun _ => 0) = coeff q x := by
    funext z
    by_cases h : z ∈ D
    · exact piecewise_eq_of_mem _ _ _ h
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact (q.zero_off e z (by by_cases hz : z ∈ a.target; exact Or.inr (by by_contra n; exact h ⟨hz,n⟩); exact Or.inl hz)).symm
  exact (eq ▸ co.measurable_piecewise continuousOn_const op.measurableSet :
    Measurable (coeff q x))

omit [T2Space Z] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z] in
theorem measurable_frame_apply (fin : P.Finite) (q : QuadraticDifferential P) (g : X ≃ₜ Z)
    (x : X) (y : Z) (u : ℂ) : Measurable fun z => frame q g x y z u := by
  have c : Continuous (fun p : (ℂ →L[ℝ] ℂ) × ℂ => p.1 (u * p.2)) := by fun_prop
  exact c.measurable.comp ((measurable_fderiv ℝ (rep g x y)).prodMk
    (((measurable_coeff fin q x).neg.pow_const (1/2:ℂ)).inv))

variable [MeasurableSpace X] [BorelSpace X] {r : Z → ℂ → ℝ}

omit [T2Space Z] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z] in
theorem measurable_local_quantities (fin : P.Finite) (q : QuadraticDifferential P)
    (g : X ≃ₜ Z) (mr : ∀ y, Measurable (r y)) (x : X) (y : Z) :
    ∃ W : X → ℝ × ℝ, Measurable W ∧ ∀ t ∈ (chartAt ℂ x).source,
      g t ∈ (chartAt ℂ y).source → W t = quantities q g r x y t := by
  classical
  let a := chartAt ℂ x
  let b := chartAt ℂ y
  let f := a.source.piecewise a (fun _ => 0)
  let k := (g ⁻¹' b.source).piecewise (b ∘ g) (fun _ => 0)
  have mf : Measurable f := a.continuousOn.measurable_piecewise continuousOn_const a.open_source.measurableSet
  have mk : Measurable k := (b.continuousOn.comp g.continuous.continuousOn (mapsTo_preimage _ _)).measurable_piecewise
    continuousOn_const (b.open_source.preimage g.continuous).measurableSet
  have mu (u : ℂ) : Measurable (fun t => frame q g x y (f t) u) :=
    (measurable_frame_apply fin q g x y u).comp mf
  have mj : Measurable (fun t => jac (frame q g x y (f t))) :=
    (show Continuous (fun p : ℂ × ℂ => (conj p.1 * p.2).im) by fun_prop).measurable.comp ((mu 1).prodMk (mu I))
  refine ⟨fun t => (r y (k t) * ‖frame q g x y (f t) 1‖,
    r y (k t) ^ 2 * jac (frame q g x y (f t))),
    (((mr y).comp mk).mul (mu 1).norm).prodMk ((((mr y).comp mk).pow_const 2).mul mj),?_⟩
  intro t ht hy
  simp only [f,k,piecewise_eq_of_mem _ _ _ (show t ∈ a.source from ht),piecewise_eq_of_mem _ _ _
    (show t ∈ g ⁻¹' b.source from hy)]
  rfl


omit [T2Space Z] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z] in
theorem choose_quantities [CompactSpace X] (fin : P.Finite) (q : QuadraticDifferential P)
    (g : X ≃ₜ Z) (mr : ∀ y, Measurable (r y)) :
    ∃ W : X → ℝ × ℝ, Measurable W ∧ ∀ t : X, ∃ (x : X) (y : Z),
      t ∈ (chartAt ℂ x).source ∧ g t ∈ (chartAt ℂ y).source ∧ W t = quantities q g r x y t := by
  classical
  let U (x : X) := (chartAt ℂ x).source ∩ g ⁻¹' (chartAt ℂ (g x)).source
  have ou (x) : IsOpen (U x) :=
    (chartAt ℂ x).open_source.inter ((chartAt ℂ (g x)).open_source.preimage g.continuous)
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover U ou
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _,mem_chart_source _ _⟩)
  have aux (b : Finset X) : ∃ W : X → ℝ × ℝ, Measurable W ∧ ∀ t ∈ ⋃ x ∈ b, U x,
      ∃ x, t ∈ U x ∧ W t = quantities q g r x (g x) t := by
    induction b using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,measurable_const,by simp⟩
    | @insert a b _ ih =>
      obtain ⟨W,mw,hw⟩ := ih
      obtain ⟨V,mv,hv⟩ := measurable_local_quantities fin q g mr a (g a)
      refine ⟨(U a).piecewise V W,Measurable.piecewise (ou a).measurableSet mv mw,?_⟩
      intro t ht
      by_cases h : t ∈ U a
      · exact ⟨a,h,(piecewise_eq_of_mem _ _ _ h).trans (hv t h.1 h.2)⟩
      rw [piecewise_eq_of_notMem _ _ _ h]
      rw [Finset.set_biUnion_insert] at ht
      exact hw t (ht.resolve_left h)
  obtain ⟨W,mw,ok⟩ := aux s
  refine ⟨W,mw,fun t => ?_⟩
  obtain ⟨x,h,e⟩ := ok t (cover (mem_univ _))
  exact ⟨x,g x,h.1,h.2,e⟩

end Teichmuller.Hubbard
