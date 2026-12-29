/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.RealizeModel
public import Foundations.RiemannSurfaces.AnnulusTransfer

@[expose] public section
open HyperbolicSurface.Representatives
/-! # Extremal distance and distortion of the marked length spectrum -/
open Surface Thurston Set
open scoped Manifold ContDiff
open Surface.Collar
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

private theorem loop_distortion [CompactSpace S]
    (fin : P.Finite) (ft : Surface.HasFiniteType S) (γ : ContinuousMap unitInterval S)
    (hyp : ∀ t : TeichmullerSpace S P, 0 < loopLength t γ)
    (x y : TeichmullerSpace S P) (D : ℝ)
    (bound : Surface.FiniteType.distance x y = D ∨ Surface.FiniteType.distance y x = D) :
    -Real.log (loopLength x γ) - -Real.log (loopLength y γ) ≤ 2 * D := by
  have hpH (t : TeichmullerSpace S P) : 0 < sSup (loopHeights t γ) := by
    by_contra! h
    exact (hyp t).not_ge (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h))
  have bdd : BddAbove (loopHeights y γ) := by
    by_contra hn
    exact (hpH y).ne (Real.sSup_of_not_bddAbove hn).symm
  let := Surface.FiniteType.metric fin ft
  have hd : Surface.FiniteType.distance x y = D := by
    rcases bound with h|h
    · exact h
    rw [← h, ← Surface.FiniteType.metric_dist fin ft, ← Surface.FiniteType.metric_dist fin ft, dist_comm]
  have step := Surface.FiniteType.annulus_transfer fin ft γ x y (Real.exp (2 * D)) (by rw [hd])
  have height : sSup (loopHeights x γ) ≤ Real.exp (2 * D) * sSup (loopHeights y γ) := by
    apply Real.sSup_le _ (mul_nonneg (Real.exp_pos _).le (hpH y).le)
    intro h hh
    obtain ⟨k, hk, hk'⟩ := step h hh
    exact hk'.trans (mul_le_mul_of_nonneg_left (le_csSup bdd hk) (Real.exp_pos _).le)
  have hlog := Real.log_le_log (hpH x) height
  rw [Real.log_mul (Real.exp_pos _).ne' (hpH y).ne', Real.log_exp] at hlog
  have eq (t : TeichmullerSpace S P) :
      Real.log (loopLength t γ) = Real.log Real.pi - (Real.log 2 + Real.log (sSup (loopHeights t γ))) := by
    have ht := hpH t
    rw [loopLength, Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul (by norm_num) ht.ne']
  rw [eq, eq]
  linarith

def spectrumW (τ : TeichmullerSpace S P) : Set ℝ :=
  {w | ∃ C, EssentialCurve P C ∧ logWeight τ C = w}

def W (τ : TeichmullerSpace S P) : ℝ := sSup (spectrumW τ)

/-- Proposition 7.2 for an arbitrary closed curve admitting a geodesic.
Positivity excludes the trivial and peripheral classes. -/
theorem proposition_7_2 [CompactSpace S]
    (fin : P.Finite) (ft : Surface.HasFiniteType S) (γ : ContinuousMap unitInterval S)
    (hyp : ∀ t : TeichmullerSpace S P, 0 < loopLength t γ)
    (x y : TeichmullerSpace S P) :
    |(-Real.log (loopLength x γ)) - (-Real.log (loopLength y γ))| ≤
      2 * Surface.FiniteType.distance x y := by
  exact abs_sub_le_iff.mpr
    ⟨loop_distortion fin ft γ hyp x y _ (.inl rfl),
     loop_distortion fin ft γ hyp y x _ (.inr rfl)⟩

/-- Cyclic cover identification between a simple loop and its unoriented
isotopy class. The height is taken with period one in both descriptions. -/
theorem _root_.Surface.FiniteType.simple_class_length [HasStraightening S] [CompactSpace S]
    (fin : P.Finite) (neg : Surface.FiniteType.Negative S P) {C : Set S} (hc : Surface.FiniteType.Essential P C) :
    ∃ γ : ContinuousMap unitInterval S, γ 0 = γ 1 ∧ (∀ s, γ s ∉ P) ∧ range γ = C ∧
      ∀ t : TeichmullerSpace S P, 0 < loopLength t γ ∧ loopLength t γ = geodesicLength t C := by
  obtain ⟨e⟩ := hc.1
  obtain ⟨cl, rng⟩ := traverse_circle e.symm
  refine ⟨traverse e.symm, cl, fun t => Set.disjoint_left.mp hc.2.1
    (show traverse e.symm t ∈ C by nth_rw 1 [← rng]; exact mem_range_self t), rng, ?_⟩
  intro x
  obtain ⟨h, pos, h₁, h₂⟩ := Surface.FiniteType.simple_cyclic_cover fin neg hc e.symm x
  unfold loopLength geodesicLength cylinderHeight
  rw [h₁.csSup_eq, h₂.csSup_eq]
  exact ⟨by positivity, rfl⟩

theorem _root_.Surface.FiniteType.log_length_bound [HasStraightening S] [CompactSpace S]
    (fin : P.Finite) (neg : Surface.FiniteType.Negative S P) {C : Set S} (hc : Surface.FiniteType.Essential P C)
    (x y : TeichmullerSpace S P) :
    |logWeight x C - logWeight y C| ≤ 2 * Surface.FiniteType.distance x y := by
  obtain ⟨γ, _, _, _, h⟩ := Surface.FiniteType.simple_class_length fin neg hc
  have t := proposition_7_2 fin neg.hasFiniteType γ (fun z => (h z).1) x y
  rw [(h x).2, (h y).2] at t
  exact t

theorem proposition_7_2_simple (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) {C : Set S} (hc : EssentialCurve P C)
    (x y : TeichmullerSpace S P) :
    |logWeight x C - logWeight y C| ≤ 2 * extremalDistance x y := by
  let := HasStraightening.of_sphere sphere
  let := sphere.some.symm.compactSpace
  rw [← Surface.FiniteType.distance_sphere sphere]
  exact Surface.FiniteType.log_length_bound fin (Or.inl ⟨sphere,hp⟩) ((Surface.FiniteType.essential_sphere sphere).mpr hc) x y

end Surface
end
