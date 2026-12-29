/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SquareBoundary
public import Foundations.RiemannSurfaces.Flat.ConeFan

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {p : X} {B L U : Set X}

namespace SquareBoundary

private theorem axis {g : ℂ → ℝ} {t : ℝ} (cg : Continuous g) (tp : 0 < t)
    (le : (g 0)^2 ≤ t) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ u in 𝓝 (0:ℂ),
      t ≤ (g u)^2 ↔ (g 0)^2 = t ∧ 0 ≤ σ * (g u - g 0) := by
  rcases le.eq_or_lt with e|l
  · rw [← e] at tp ⊢
    rcases lt_or_gt_of_ne (show g 0 ≠ 0 by intro z; rw [z] at tp; norm_num at tp) with h|h
    · refine ⟨-1,Or.inr rfl,?_⟩
      filter_upwards [cg.continuousAt (x := 0) (gt_mem_nhds h)] with u hu
      have a : g u < 0 := hu
      simp only [true_and,neg_one_mul,Left.nonneg_neg_iff,sub_nonpos]
      constructor
      · intro k; nlinarith
      · intro k; nlinarith
    refine ⟨1,Or.inl rfl,?_⟩
    filter_upwards [cg.continuousAt (x := 0) (lt_mem_nhds h)] with u hu
    have a : 0 < g u := hu
    simp only [true_and,one_mul,sub_nonneg]
    constructor
    · intro k; nlinarith
    · intro k; nlinarith
  refine ⟨1,Or.inl rfl,?_⟩
  filter_upwards [(cg.pow 2).continuousAt (x := 0) (gt_mem_nhds l)] with u hu
  exact iff_of_false (not_le.mpr hu) fun m => l.ne m.1

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem of_gauge {Y F : Set X} {f : ℂ → X} {D : Set ℂ} {t : ℝ} {c : ℂ}
    (op : IsOpen D) (nf : NaturalDevelopment q D f) (z : (0:ℂ) ∈ D)
    (tp : 0 < t) (level : ConeFan.squareGauge ((0-c)^2) = 2*t)
    (corners : ((0-c)^2).re = 0 → f 0 ∈ F)
    (germ : ∀ᶠ u in 𝓝 (0:ℂ), f u ∈ Y ↔ 2*t ≤ ConeFan.squareGauge ((u-c)^2)) :
    SquareBoundary q Y F (f 0) := by
  rw [ConeFan.squareGauge_sq] at level
  have tmax : max ((0-c).re^2) ((0-c).im^2) = t := by linarith
  obtain ⟨σ,sx,ax⟩ := axis (g := fun u => (u-c).re) (by fun_prop) tp
    ((le_max_left _ _).trans tmax.le)
  obtain ⟨τ,sy,ay⟩ := axis (g := fun u => (u-c).im) (by fun_prop) tp
    ((le_max_right _ _).trans tmax.le)
  have eq : ∀ᶠ u in 𝓝 (0:ℂ), f u ∈ Y ↔
      ((0-c).re^2 = t ∧ 0 ≤ σ*u.re) ∨ ((0-c).im^2 = t ∧ 0 ≤ τ*u.im) := by
    filter_upwards [germ,ax,ay] with u gu x y
    rw [gu,ConeFan.squareGauge_sq,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),le_max_iff,x,y]
    simp
  refine ⟨D,f,σ,τ,op,nf,z,rfl,sx,sy,?_⟩
  by_cases x : (0-c).re^2 = t
  · by_cases y : (0-c).im^2 = t
    · left
      refine ⟨corners ?_,?_⟩
      · rw [sq,mul_re]; nlinarith
      exact eq.mono fun _ e => by simpa only [x,y,true_and] using e
    right; left
    exact eq.mono fun _ e => by simpa only [x,y,true_and,false_and,or_false] using e
  have y : (0-c).im^2 = t :=
    ((max_choice ((0-c).re^2) ((0-c).im^2)).resolve_left (fun h => x (h.symm.trans tmax))).symm.trans tmax
  right; right
  exact eq.mono fun _ e => by simpa only [x,y,true_and,false_and,false_or] using e
end SquareBoundary

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem square_corners_finite (C : ConeCoordinate q p) (t : ℝ) :
    {x ∈ C.surfaceDomain | ConeFan.squareGauge (C.squaredCoord x) = 2*t ∧
      (C.squaredCoord x).re = 0}.Finite := by
  apply Set.Finite.of_finite_image (f := C.ζ ∘ C.e.val) _
    (C.surfaceCoord_inj.mono (fun x (h : x ∈ {x ∈ C.surfaceDomain | ConeFan.squareGauge (C.squaredCoord x) = 2*t ∧ (C.squaredCoord x).re = 0}) => h.1))
  refine (horizontal_section_finite (C.n*2) (by have := C.pos; omega) (-((2*t)^2))).subset ?_
  rintro _ ⟨x,⟨_,g,h⟩,rfl⟩
  simp only [ConeFan.squareGauge,h,abs_zero,add_zero] at g
  rw [mem_ofPred_eq,pow_mul]
  change (C.squaredCoord x)^2 = _
  have sq := Complex.normSq_eq_norm_sq (C.squaredCoord x)
  rw [Complex.normSq_apply,g,h] at sq
  apply Complex.ext <;> simp [pow_two,mul_re,mul_im,h]; nlinarith

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem SquareBoundary.transfer {F G Y W : Set X} {x : X} (h : SquareBoundary q Y F x)
    (g : ∀ᶠ y in 𝓝 x, y ∈ W ↔ y ∈ Y) (sub : F ⊆ G) : SquareBoundary q W G x := by
  obtain ⟨D,f,σ,τ,op,nf,z,rfl,a,b,e⟩ := h
  have near := (nf.hol.continuousOn.continuousAt (op.mem_nhds z)).eventually g
  refine ⟨D,f,σ,τ,op,nf,z,rfl,a,b,?_⟩
  rcases e with ⟨m,h⟩|h|h
  · exact Or.inl ⟨sub m,(near.and h).mono fun _ u => u.1.trans u.2⟩
  · exact Or.inr (Or.inl ((near.and h).mono fun _ u => u.1.trans u.2))
  · exact Or.inr (Or.inr ((near.and h).mono fun _ u => u.1.trans u.2))
end Teichmuller.Hubbard
