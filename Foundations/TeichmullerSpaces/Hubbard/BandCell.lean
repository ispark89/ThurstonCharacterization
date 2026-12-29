/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BandShift
public import Foundations.TeichmullerSpaces.Hubbard.Tilted

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}

/-- A horizontal period on an immersed band has a primitive generator.
If the immersion also identifies two heights, use a single open cell
of the least transverse period. Only the two boundary rows are lost. -/
theorem band_periods (I : Set ℝ) (o : IsOpen I) (cv : Convex ℝ I) (z0 : (0:ℝ) ∈ I)
    {f : ℂ → X} (nf : NaturalDevelopment q (Complex.im ⁻¹' I) f)
    (T : ℝ) (tp : 0 < T) (hit : f 0 = f (T:ℂ)) :
    ∃ c > (0:ℝ), (∀ z : ℂ, z.im ∈ I → f (z+c) = f z) ∧
      ∃ J : Set ℝ, IsOpen J ∧ Convex ℝ J ∧ J.Nonempty ∧ J ⊆ I ∧
        (∀ z : ℂ, z.im ∈ J → ∀ w : ℂ, w.im ∈ J → f z = f w →
          ∃ k : ℤ, z = w + (k:ℂ)*(c:ℂ)) ∧
        f '' (Complex.im ⁻¹' I) ⊆ closure (f '' (Complex.im ⁻¹' J)) := by
  obtain ⟨c,cp,per,primitive⟩ := Band.least_period o cv z0 nf tp hit
  refine ⟨c,cp,per,?_⟩
  by_cases tilt : ∃ u : ℂ, u.im ∈ I ∧ ∃ v : ℂ, v.im ∈ I ∧ u.im < v.im ∧ f u = f v
  · obtain ⟨u,hu,v,hv,lt,e⟩ := tilt
    obtain ⟨w,hw,uw,ew,low⟩ := Band.least_tilt o cv nf cp per hu hv lt e
    have sub : Ioo u.im w.im ⊆ I := Ioo_subset_Icc_self.trans (cv.ordConnected.out hu hw)
    refine ⟨_,isOpen_Ioo,convex_Ioo _ _,nonempty_Ioo.mpr uw,sub,?_,
      Band.dense_cell o cv nf hu hw uw ew⟩
    intro x hx y hy eq
    apply primitive y (sub hy) x _ eq.symm
    rcases lt_trichotomy x.im y.im with h|h|h
    · linarith [low x (sub hx) y (sub hy) h eq,hx.1,hy.2]
    · exact h
    · linarith [low y (sub hy) x (sub hx) h eq.symm,hy.1,hx.2]
  refine ⟨I,o,cv,⟨0,z0⟩,Subset.rfl,?_,subset_closure⟩
  intro x hx y hy eq
  apply primitive y hy x _ eq.symm
  rcases lt_trichotomy x.im y.im with h|h|h
  · exact (tilt ⟨x,hx,y,hy,h,eq⟩).elim
  · exact h
  · exact (tilt ⟨y,hy,x,hx,h,eq.symm⟩).elim

end Teichmuller.Hubbard
