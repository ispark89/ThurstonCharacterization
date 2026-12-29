/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BandCell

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
  [ConnectedSpace X]

/-- Two independent translation periods give a compact parallelogram
image in the regular locus. Connectedness then rules out singularities. -/
theorem Band.tilt_univ {A : Set ℝ} {c : ℝ} (o : IsOpen A) (cv : Convex ℝ A)
    (nf : NaturalDevelopment q (im ⁻¹' A) f) (cp : 0 < c)
    (per : ∀ z : ℂ, z.im ∈ A → f (z+c) = f z)
    {u v : ℂ} (hu : u.im ∈ A) (hv : v.im ∈ A) (lt : u.im < v.im) (e : f u = f v) :
    f '' (im ⁻¹' A) = univ := by
  let g := fun p : ℝ × ℝ => xy p.1 p.2
  let R := g '' (Icc 0 c ×ˢ Icc u.im v.im)
  have rc : IsCompact R :=
    (isCompact_Icc.prod isCompact_Icc).image (show Continuous g by unfold g xy; fun_prop)
  have sub : R ⊆ im ⁻¹' A := by
    rintro _ ⟨⟨x,y⟩,m,rfl⟩
    change x ∈ Icc 0 c ∧ y ∈ Icc u.im v.im at m
    change (xy x y).im ∈ A
    simpa [xy] using cv.ordConnected.out hu hv m.2
  have inc : f '' (im ⁻¹' Ioo u.im v.im) ⊆ f '' R := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨k,hk⟩ := Band.reduce z.re cp
    have a : z.im ∈ A := cv.ordConnected.out hu hv (Ioo_subset_Icc_self hz)
    refine ⟨_,?_,Band.real_shift per z a k⟩
    let t := z-(k:ℂ)*c
    refine ⟨(t.re,t.im),?_,re_add_im t⟩
    change t.re ∈ Icc 0 c ∧ t.im ∈ Icc u.im v.im
    exact ⟨by simpa [t] using Ico_subset_Icc_self hk,
      by simpa [t] using Ioo_subset_Icc_self (show z.im ∈ Ioo u.im v.im from hz)⟩
  have cc := rc.image_of_continuousOn (nf.hol.continuousOn.mono sub)
  have eq : f '' (im ⁻¹' A) = f '' R := subset_antisymm
    ((Band.dense_cell o cv nf hu hv lt e).trans (closure_minimal inc cc.isClosed))
    (image_mono sub)
  have op : IsOpen (f '' (im ⁻¹' A)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    have od := o.preimage continuous_im
    rw [← nf.map_nhds od hz,Filter.mem_map]
    exact mem_of_superset (od.mem_nhds hz) (subset_preimage_image _ _)
  have cl : IsClosed (f '' (im ⁻¹' A)) := by rw [eq]; exact cc.isClosed
  have ne : (f '' (im ⁻¹' A)).Nonempty := ⟨f u,u,hu,rfl⟩
  exact (isClopen_iff.mp ⟨cl,op⟩).resolve_left ne.ne_empty

/-- In the presence of a singularity, the entire periodic band is embedded
modulo its primitive real period. -/
theorem band_periods_singular (I : Set ℝ) (o : IsOpen I) (cv : Convex ℝ I) (z0 : (0:ℝ) ∈ I)
    {f : ℂ → X} (nf : NaturalDevelopment q (Complex.im ⁻¹' I) f)
    (T : ℝ) (tp : 0 < T) (hit : f 0 = f (T:ℂ)) (sing : (singularSet q).Nonempty) :
    ∃ c > (0:ℝ), (∀ z : ℂ, z.im ∈ I → f (z+c) = f z) ∧
      ∀ z : ℂ, z.im ∈ I → ∀ w : ℂ, w.im ∈ I → f z = f w →
        ∃ k : ℤ, z = w + (k:ℂ)*(c:ℂ) := by
  obtain ⟨c,cp,per,primitive⟩ := Band.least_period o cv z0 nf tp hit
  have no : f '' (im ⁻¹' I) ≠ univ := by
    intro e
    obtain ⟨p,hp⟩ := sing
    obtain ⟨x,hx,h⟩ := (show p ∈ f '' (im ⁻¹' I) by rw [e]; trivial)
    exact nf.avoids_singularSet hx (h.symm ▸ hp)
  refine ⟨c,cp,per,?_⟩
  intro x hx y hy eq
  apply primitive y hy x _ eq.symm
  rcases lt_trichotomy x.im y.im with l|l|l
  · exact (no (Band.tilt_univ o cv nf cp per hx hy l eq)).elim
  · exact l
  · exact (no (Band.tilt_univ o cv nf cp per hy hx l eq.symm)).elim

end Teichmuller.Hubbard
