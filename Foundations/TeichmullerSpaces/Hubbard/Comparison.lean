/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Distortion
public import Foundations.TeichmullerSpaces.Hubbard.Area
public import Foundations.TeichmullerSpaces.Hubbard.Conformal

@[expose] public section
/-! # The length–area comparison in surface charts
Hubbard's horizontal direction belongs to the negative of the
differential in TeichmullerMap. Only the horizontal speed and area
ratio are needed. The ring inequality gives the operator bound.
-/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {μ : Ball X} {K L : ℝ} {h g : X ≃ₜ Z}

def coeff (q : QuadraticDifferential P) (x : X) :=
  q.coeff ⟨chartAt ℂ x,chart_mem_atlas _ _⟩

omit [T2Space X] in
theorem preferred_tensor (dir : TensorOf q ((K-1)/(K+1)) μ) (x : X) :
    ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      μ.val (localParam x) z = -(((K-1)/(K+1) : ℝ) : ℂ) * conj (coeff q x z) /
        (‖coeff q x z‖ : ℂ) := by
  let a := chartAt ℂ x
  let e : Coordinate X := ⟨a,chart_mem_atlas _ _⟩
  filter_upwards [dir.2 (localParam x)] with z hz ha
  have idn : (a ∘ a.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [a.open_target.mem_nhds ha] with w hw
    exact a.right_inv hw
  have de : deriv (a ∘ a.symm) z = 1 := by rw [idn.deriv_eq,deriv_id]
  have he := hz ha e (a.map_target ha)
  change μ.val _ z = _ * conj (q.coeff e (a (a.symm z)) * deriv (a ∘ a.symm) z ^ 2) /
    (‖q.coeff e (a (a.symm z)) * deriv (a ∘ a.symm) z ^ 2‖ : ℂ) at he
  rw [a.right_inv ha,de,one_pow,mul_one] at he
  exact he

/-- The scalar r converts target flat lengths to target chart units. -/
def Reads (q : QuadraticDifferential P) (g : X ≃ₜ Z) (H J : X → ℝ)
    (x : X) (y : Z) (z : ℂ) : Prop :=
  let a := chartAt ℂ x
  let w := chartAt ℂ y ∘ g ∘ a.symm
  ∃ (d : ℂ) (T : ℂ →L[ℝ] ℂ) (r : ℝ), d ≠ 0 ∧ d^2 = -coeff q x z ∧ 0 < r ∧
    fderiv ℝ w z = T.comp (scale d) ∧
    ‖T 1‖ = r * H (a.symm z) ∧ jac T = r^2 * J (a.symm z)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem read_bound {x : X} {y : Z} {z : ℂ} {H J : X → ℝ}
    (one : 1 ≤ L) (hp : 0 < K) (read : Reads q g H J x y z)
    (bd : bound ((L-1)/(L+1)) (chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm) z) :
    let v := (chartAt ℂ x).symm z
    let T := fderiv ℝ (chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm) z
    0 ≤ H v ∧ H v ^ 2 ≤ L * J v ∧
      (L = K → H v ^ 2 = K * J v →
        dbar T = -(((K-1)/(K+1) : ℝ) : ℂ) * conj (coeff q x z) /
          (‖coeff q x z‖ : ℂ) * dz T) := by
  obtain ⟨d,T,r,nd,ds,rp,der,sp,ja⟩ := read
  obtain ⟨_,b⟩ := bd
  rw [der] at b
  have op := sharp_frame one nd b
  have hor := horizontal_bound T
  have est := (pow_le_pow_left₀ (norm_nonneg _) hor 2).trans op
  rw [sp,mul_pow,ja,mul_left_comm L] at est
  refine ⟨nonneg_of_mul_nonneg_right (sp ▸ norm_nonneg (T 1)) rp,
    le_of_mul_le_mul_left est (sq_pos_of_pos rp),?_⟩
  intro lk eq
  have sat : ‖T 1‖^2 = L * jac T := by rw [sp,mul_pow,ja,eq,lk]; ring
  have e : ‖T‖ = ‖T 1‖ := le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (op.trans_eq sat.symm)) hor
  have j : ‖T‖^2 = K * jac T := by rw [e,sat,lk]
  rw [der,horizontal_tensor hp e j,ds]
  simp

/-- The measure class is specified in the same preferred coordinates
used by the surface Weyl lemma. -/
structure FlatIntegrals [MeasurableSpace X] (q : QuadraticDifferential P)
    (g : X ≃ₜ Z) (K : ℝ) (m : Measure X) (H J : X → ℝ) : Prop where
  charts : ∀ A : X → Prop, (∀ᵐ t ∂m, A t) ↔ ∀ (x : X) (y : Z),
    ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source → A ((chartAt ℂ x).symm z)
  read : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
    g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source → Reads q g H J x y z
  area : (∫ t, J t ∂m) = 1 / K


variable [MeasurableSpace X] {m : Measure X} {H J : X → ℝ}

/-- Sharp distortion and the equality equation in the original atlas. -/
theorem FlatIntegrals.sharp (D : FlatIntegrals q g K m H J)
    (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g))
    (qc : RingQC L g) (hp : 0 < K) (dir : TensorOf q ((K-1)/(K+1)) μ) :
    (∀ᵐ t ∂m, 0 ≤ H t ∧ H t ^ 2 ≤ L * J t) ∧
    (L = K → (∀ᵐ t ∂m, H t ^ 2 = K * J t) →
      ∀ x, LocalEq g x (μ.val (localParam x))) := by
  have bd := preferred_sharp b pos g orient qc
  constructor
  · apply (D.charts _).mpr
    intro x y
    filter_upwards [bd x y,D.read x y] with z bz rz ha hb
    have e := read_bound qc.1 hp (rz ha hb) (bz ha hb)
    exact ⟨e.1,e.2.1⟩
  · intro eq he x
    filter_upwards [bd x (g x),D.read x (g x),(D.charts _).mp he x (g x),
      preferred_tensor dir x] with z bz rz ez az ha hb
    refine ⟨(bz ha hb).1,?_⟩
    rw [az ha]
    exact (read_bound qc.1 hp (rz ha hb) (bz ha hb)).2.2 eq (ez ha hb)

theorem FlatIntegrals.comparison [IsProbabilityMeasure m] (D : FlatIntegrals q g K m H J)
    (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g))
    (qc : RingQC L g) (hp : 0 < K) (dir : TensorOf q ((K-1)/(K+1)) μ)
    (pieces : ArbitrarilyFine m H) :
    K ≤ L ∧ (L = K → ∀ x, LocalEq g x (μ.val (localParam x))) := by
  obtain ⟨est,rid⟩ := D.sharp b pos orient qc hp dir
  obtain ⟨le,eq⟩ := extremality (n := H) hp D.area
    (est.mono (fun _ e => ⟨e.1,le_rfl⟩)) (est.mono (fun _ e => e.2)) pieces
  exact ⟨le,fun e => rid e ((eq e).mono fun _ h => h.2.2)⟩

end Teichmuller.Hubbard
