/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Foliations.CurveCoordinates
public import Foundations.RiemannSurfaces.Flat.ScaleCylinder
public import Foundations.TeichmullerSpaces.Foliations.LocalUniformQ
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteStrebel

@[expose] public section
open RiemannSurface.Flat
/-! # Conditional approximation in horizontal intersection coordinates

This optional development takes a realization as an explicit hypothesis.
It recovers a prescribed cylinder height by rescaling a Jenkins–Strebel
differential. The main proof uses prescribed moduli directly. -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
open Surface
open FiniteType
namespace Teichmuller.Foliations.MF
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

/-- The horizontal foliation convention uses |Im dz| in a natural coordinate.
Only the behavior at zero and on a filling cylinder is needed to specify the
normalization. L is a chosen intersection-coordinate model. -/
structure Realization (P : Set X) (L : Set (Coordinates P)) where
  form : ↥L ≃ QuadraticDifferential P
  continuous : CompactConvergence form
  zero : ∀ t, t.val = 0 → ∀ z, z ∈ (form t).zeroLocus
  horizontal : ∀ (q : QuadraticDifferential P) (B : Cylinder P) (c : Curve P),
    (Presentation.charts X).Maximal q B →
    (Presentation.charts X).Almost (fun x => x ∈ B.region) →
    CurveIsotopic P B.core c.val → (form.symm q).val = ray c B.h

end Teichmuller.Foliations.MF

namespace Teichmuller.Foliations.MF
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {P : Set X} {L : Set (Coordinates P)}

/-- Rescale a single cylinder to give its core class a specified height. -/
theorem filling_of_height (fin : P.Finite)
    (c : Curve P) {w : ℝ} (hw : 0 < w) :
    ∃ (q : QuadraticDifferential P) (B : Cylinder P),
      (Presentation.charts X).Maximal q B ∧
      (Presentation.charts X).Almost (fun x => x ∈ B.region) ∧
      CurveIsotopic P B.core c.val ∧ B.h = w := by
  let Γ : CurveSystem P 1 := ⟨one_pos,fun _ => c.val,fun _ => c.property,
    fun i j ne => (ne (Subsingleton.elim i j)).elim,
    fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  obtain ⟨q,⟨_,A,_,_,info,_,all⟩,_⟩ :=
    RiemannSurface.jenkins_strebel_moduli_assigned_finite_type (.charts X) fin Γ (fun _ => 1) (fun _ => one_pos)
  have full : (Presentation.charts X).Almost (fun x => x ∈ (A 0).region) := by
    refine (Presentation.charts X).almost_mono all ?_
    rintro x ⟨i,h⟩
    rwa [Subsingleton.elim i 0] at h
  obtain ⟨q',B,m,f,core,h⟩ := rescale_filling (info 0).1 full hw
  exact ⟨q',B,m,f,core.symm ▸ (show CurveIsotopic P (A 0).core c.val from (info 0).2.1),h⟩

def Filling (q : QuadraticDifferential P) : Prop :=
  ∃ (c : Curve P) (B : Cylinder P), (Presentation.charts X).Maximal q B ∧
    CurveIsotopic P B.core c.val ∧ (Presentation.charts X).Almost (fun x => x ∈ B.region)

theorem Realization.filling (H : Realization P L) (fin : P.Finite)
    {t : ↥L} (simple_t : t.val ∈ simple P) : Filling (H.form t) := by
  obtain ⟨c,w,hw,eq⟩ := simple_t
  obtain ⟨q,B,m,f,core,h⟩ := filling_of_height fin c hw
  have idq : H.form t = q := H.form.eq_symm_apply.mp (Subtype.ext (by
    rw [eq,H.horizontal q B c m f core,h]))
  rw [idq]
  exact ⟨c,B,m,core,f⟩

/-- An intrinsic approximation result on a fixed finite-type Riemann surface. -/
def Approximable (q : QuadraticDifferential P) : Prop :=
  ∃ b : ℕ → QuadraticDifferential P, (∀ n, Filling (b n)) ∧
    ∀ z ∉ P, ∀ e : Coordinate X, z ∈ e.val.source →
      Tendsto (fun n => (b n).coeff e (e.val z)) atTop (𝓝 (q.coeff e (e.val z)))

theorem Realization.approx (H : Realization P L) (fin : P.Finite)
    (incl : simple P ⊆ L) (dense : ∀ f ∈ L, f ≠ 0 → f ∈ closure (simple P))
    {q : QuadraticDifferential P} (nz : ∃ z, z ∉ q.zeroLocus) : Approximable q := by
  obtain ⟨t,rfl⟩ := H.form.surjective q
  obtain ⟨z,hz⟩ := nz
  let D : Set ↥L := {u | u.val ∈ simple P}
  have cl : t ∈ closure D := by
    apply closure_subtype.mpr
    refine closure_mono ?_ (dense _ t.property fun eq => hz (H.zero t eq z))
    exact fun f hf => ⟨⟨f,incl hf⟩,hf,rfl⟩
  obtain ⟨a,ha,lim⟩ := select_coefficients fin H.continuous cl
  exact ⟨H.form ∘ a,fun n => H.filling fin (ha n),lim⟩

/-- Density follows if the correspondence on the single-curve completion is given. -/
theorem one_cylinder_density (H : Realization P (space P)) (fin : P.Finite)
    {q : QuadraticDifferential P} (nz : ∃ z, z ∉ q.zeroLocus) : Approximable q := by
  exact H.approx fin (fun _ h => subset_closure (.inr h))
    (fun _ h => simple_dense_away_zero h) nz

/-- Independent route starting with the larger multicurve completion.
Here the Dehn twist estimate is used explicitly. -/
theorem via_multitwists (H : Realization P (closure (insert 0 (multi P))))
    (tw : TwistEstimate P) (fin : P.Finite)
    {q : QuadraticDifferential P} (nz : ∃ z, z ∉ q.zeroLocus) : Approximable q := by
  rw [completion_eq tw] at H
  exact H.approx fin (fun _ h => subset_closure (.inr h))
    (fun _ h => simple_dense_away_zero h) nz

end Teichmuller.Foliations.MF

end
