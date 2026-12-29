/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FiniteEndpoint
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19

/-! Finite zero and pole set, cone coordinates, and finite time limits for an
arbitrary nonzero integrable quadratic differential, without closed leaves. -/

@[expose] public section
open Complex Surface Surface.FiniteType Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] {P : Set X}
  {q : QuadraticDifferential P}

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem coefficient_nonzero_of_area (area : q.area univ = 1) :
    ∃ x, x ∉ q.zeroLocus := by
  by_contra! bad
  have vanish (e : Coordinate X) (z : ℂ) : q.coeff e z = 0 := by
    by_cases hz : z ∈ e.val.target
    · simpa [e.val.right_inv hz] using bad (e.val.symm z) e (e.val.map_target hz)
    exact q.zero_off e z (.inl hz)
  have zero : q.area univ ≤ 0 := by
    unfold QuadraticDifferential.area
    apply csSup_le
    · exact ⟨0,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
    · rintro a ⟨n,e,s,_,_,rfl⟩
      simp [vanish]
  linarith

omit [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- The germ at every point is nonzero, including at marked points. -/
theorem nonzero_germ_of_nonzero (nz : ∃ x, x ∉ q.zeroLocus)
    (e : Coordinate X) (a : ℂ) (ha : a ∈ e.val.target) :
    ¬∀ᶠ z in 𝓝 a, q.coeff e z = 0 := by
  intro ev
  have f := (q.finite_zeros nz).image e.val
  have near : e.val '' q.zeroLocus ∈ 𝓝 a := by
    filter_upwards [ev,e.val.open_target.mem_nhds ha] with z hz ht
    have hz' : e.val.symm z ∈ q.zeroLocus :=
      (q.at_chart e (e.val.map_target ht)).mpr (by rwa [e.val.right_inv ht])
    exact ⟨e.val.symm z,hz',e.val.right_inv ht⟩
  exact (infinite_of_mem_nhds a near) f

omit [IsManifold 𝓘(ℂ) ω X] in
theorem singularSet_finite (nz : ∃ x, x ∉ q.zeroLocus) :
    (singularSet q).Finite := by
  apply (q.finite_zeros nz).subset
  rintro x (hx|hx) e he
  · exact q.zero_off e _ (.inr (by rwa [e.val.left_inv he]))
  · exact unmarkedZeros_coeff_zero q hx e he

omit [IsManifold 𝓘(ℂ) ω X] in
theorem coneCoordinate_of_nonzero (nz : ∃ x, x ∉ q.zeroLocus) (p : X) :
    Nonempty (ConeCoordinate q p) :=
  coneCoordinate_of_nonzero_germs q (nonzero_germ_of_nonzero nz) p

/-- Every finite regular trajectory, whether periodic or not, converges in
the compactification. The point can be a removable mark, a pole, a zero,
or a regular point. -/
theorem finite_vertical_limit_of_nonzero (nz : ∃ x, x ∉ q.zeroLocus)
    {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {x T : ℝ} (hT : 0 < T)
    (seg : ∀ t ∈ Ioo 0 T, (x:ℂ)+(t:ℂ)*I ∈ D) :
    ∃ p : X, Tendsto (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) (𝓝[<] T) (𝓝 p) := by
  obtain ⟨p,_,hp⟩ := finite_vertical_limit_of_cones (coneCoordinate_of_nonzero nz)
    op nd isCompact_univ hT (fun t ht => ⟨seg t ht,mem_univ _⟩)
  exact ⟨p,hp⟩

end RiemannSurface.Flat
