/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FlatSpeed
public import Foundations.RiemannSurfaces.Flat.FlatLine
@[expose] public section
open RiemannSurface.Flat
open Surface Thurston Thurston.Sphere Set MeasureTheory Filter Topology
open scoped Thurston.Sphere OnePoint Manifold ContDiff

namespace Surface
noncomputable section
section
open FiniteType
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Jenkins–Strebel, DH Proposition 4.2 (p. 274), in finite type.
The unique differential has area one. Its maximal horizontal cylinders
have moduli s * v i for one common s > 0. The sphere proof uses the
polynomial presentation, and the surface version uses chart coefficients. -/
axiom _root_.RiemannSurface.jenkins_strebel_moduli_assigned_finite_type {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (M : Presentation X) {P : Set X}
    (hp : P.Finite) {n : ℕ} (Γ : CurveSystem P n)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃! q : M.Form P, M.Strebel Γ v q

/-- Compatibility with the name used in v22. -/
theorem External.jenkins_strebel_finite_type {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (M : Presentation X) {P : Set X}
    (hp : P.Finite) {n : ℕ} (Γ : CurveSystem P n)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃! q : M.Form P, M.Strebel Γ v q :=
  RiemannSurface.jenkins_strebel_moduli_assigned_finite_type M hp Γ v hv

/-- Jenkins–Strebel for a finite-type hyperbolic Riemann surface.
The modulus vector is specified up to a positive common scale. -/
theorem External.finite_jenkins_strebel {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (M : Presentation X) {P : Set X}
    (hp : P.Finite) (_neg : Negative X P) {n : ℕ} (Γ : CurveSystem P n)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃! q : M.Form P, M.Strebel Γ v q :=
  RiemannSurface.jenkins_strebel_moduli_assigned_finite_type M hp Γ v hv

/-- A sufficient condition for deriving the area comparison from
lengths. The conditional proof below can be used independently of the
Grötzsch axiom. The main proof assumes no separate law for loops. -/
def _root_.Surface.FiniteType.FlatCoreLaw (M : Presentation X) {P : Set X} (q : M.Form P)
    (A B : Cylinder P) : Prop :=
  ∀ ρ : ℂ → ℝ, (∀ z, 0 ≤ ρ z) → M.IsDensity q B ρ →
  ∀ y : ℝ, |y| < B.h/2 →
    (IntegrableOn (fun x : ℝ => ρ (x+y*Complex.I)) (Ioo 0 B.c) →
      A.c ≤ ∫ x in Ioo (0:ℝ) B.c, ρ (x+y*Complex.I)) ∧
    ((∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 B.c), ρ (x+y*Complex.I) = A.c/B.c) →
      ∃ (s : ℝ) (t : ℂ), 0 < |s| ∧ |s| * B.c = A.c ∧
        ∀ x : ℝ, (s : ℂ) * (x+y*Complex.I) + t ∈ strip A.h ∧
          B.g (x+y*Complex.I) = A.g ((s : ℂ) * (x+y*Complex.I) + t))

/-- Grötzsch comparison, DH Proposition 4.3 (p. 274), in finite type.
B is a conformally embedded test cylinder, and A is a maximal horizontal
cylinder for q in the same core class. The equality case requires negative
Euler characteristic, since two maximal cylinders on an unmarked flat
torus may omit different leaves. -/
axiom _root_.RiemannSurface.groetzsch_finite_type {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (M : Presentation X) {P : Set X}
    (hp : P.Finite) (q : M.Form P)
    (hclosed : M.ClosedLeaves q) (A B : Cylinder P) (hA : M.Maximal q A)
    (hcore : CurveIsotopic P B.core A.core) :
    B.modulus * A.c ^ 2 ≤ M.area q B.region ∧
      (Negative X P → M.area q B.region = B.modulus * A.c ^ 2 → B.StraightIn A)

/-- The passage from the length theorem to the full area comparison
and a single affine parametrization is independent of geometric inputs. -/
theorem _root_.Surface.FiniteType.area_of_flat_core (M : Presentation X) {P : Set X}
    (hp : P.Finite) (q : M.Form P) (A B : Cylinder P) (law : FlatCoreLaw M q A B) :
    B.modulus * A.c ^ 2 ≤ M.area q B.region ∧
      (M.area q B.region = B.modulus * A.c ^ 2 → B.StraightIn A) := by
  obtain ⟨ρ,m,pos,dens,int,le⟩ := flat_area M hp q B
  have h := law ρ pos dens
  obtain ⟨bd,sharp⟩ := flat_integral B A.cpos ρ m pos int (fun y hy => (h y hy).1)
  refine ⟨bd.trans le,fun eq => ?_⟩
  have a := sharp (le_antisymm (le.trans_eq eq) bd)
  have speed := all_speeds M q B ρ pos dens A.cpos (a.mono fun _ l hy => (l hy).2)
  apply Cylinder.straight_of_local
  intro z hz
  obtain ⟨s,t,p,e,line⟩ := (h z.im hz).2 (speed z.im hz)
  simpa only [Complex.re_add_im] using B.local_of_line A z.im hz p e line z.re

/-- Grötzsch area inequality with the straightness case on a finite-type
hyperbolic Riemann surface. An unmarked flat torus must be excluded:
there different omitted leaves can give equal-area maximal cylinders. -/
theorem External.finite_strebel_area {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (M : Presentation X) {P : Set X}
    (hp : P.Finite) (neg : Negative X P) (q : M.Form P)
    (hclosed : M.ClosedLeaves q) (A B : Cylinder P) (hA : M.Maximal q A)
    (hcore : CurveIsotopic P B.core A.core) :
    B.modulus * A.c ^ 2 ≤ M.area q B.region ∧
      (M.area q B.region = B.modulus * A.c ^ 2 → B.StraightIn A) := by
  have cmp := RiemannSurface.groetzsch_finite_type M hp q hclosed A B hA hcore
  exact ⟨cmp.1, cmp.2 neg⟩

/-- Simultaneous area comparison for a finite collection of test cylinders.
The reference cylinders may repeat, as happens for distinct lifts with
parallel cores. Equality in the sum forces every test cylinder to be straight. -/
theorem _root_.Surface.FiniteType.area_comparison (M : Presentation X) {P : Set X}
    (hp : P.Finite) (neg : Negative X P) (q : M.Form P) (hclosed : M.ClosedLeaves q)
    {ι : Type} [Fintype ι] (A B : ι → Cylinder P) (hA : ∀ i, M.Maximal q (A i))
    (hcore : ∀ i, CurveIsotopic P (B i).core (A i).core) :
    (∑ i, (B i).modulus * (A i).c ^ 2) ≤ ∑ i, M.area q (B i).region ∧
    ((∑ i, M.area q (B i).region) = ∑ i, (B i).modulus * (A i).c ^ 2 →
      ∀ i, (B i).StraightIn (A i)) := by
  have cmp (i : ι) :=
    External.finite_strebel_area M hp neg q hclosed (A i) (B i) (hA i) (hcore i)
  have bd : ∀ i ∈ Finset.univ, (B i).modulus * (A i).c ^ 2 ≤ M.area q (B i).region :=
    fun i _ => (cmp i).1
  refine ⟨Finset.sum_le_sum bd,fun eq i => (cmp i).2 ?_⟩
  exact ((Finset.sum_eq_sum_iff_of_le bd).mp eq.symm i (Finset.mem_univ i)).symm

/-- The chart presentation applies directly to arbitrary compact Riemann
surfaces punctured at finitely many points and gives a differential whose
regular horizontal cylinders cover almost every point. -/
theorem _root_.Surface.FiniteType.strebel_on_surface {P : Set X} (hp : P.Finite) (neg : Negative X P)
    {n : ℕ} (Γ : CurveSystem P n) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃! q : QuadraticDifferential P, (Presentation.charts X).Strebel Γ v q ∧
      (Presentation.charts X).ClosedLeaves q := by
  apply (existsUnique_congr _).mp (External.finite_jenkins_strebel (.charts X) hp neg Γ v hv)
  exact fun _ => ⟨fun h => ⟨h, Presentation.closed_of_strebel _ h⟩,And.left⟩

end
end
end Surface
