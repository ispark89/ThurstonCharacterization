/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ConeBump

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}
  {p : X}

omit [T2Space X] in
private theorem closer_radius (B : ConeCoordinate q p) {x : X} (src : x ∈ B.surfaceDomain)
    (reg : x ∉ singularSet q) (ne : x ≠ p) (φ : FlatTest q K) {L : Set X} (xl : L ∈ 𝓝 x) :
    ∃ y ∈ L, coneRadius B y < coneRadius B x ∧
      dist (φ.val x) (φ.val y) < (‖stretch 1 (1/K)‖+1) * (coneRadius B x - coneRadius B y) := by
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development reg
  subst x
  obtain ⟨c,hc⟩ := radius_germ B vo ng v0 src ne
  have e : coneRadius B (g 0) = ‖c‖ := by simpa using hc.self_of_nhds
  have cp : 0 < ‖c‖ := e ▸ Real.sqrt_pos.mpr (norm_pos_iff.mpr (B.squaredCoord_ne_zero src ne))
  have ct := ng.hol.continuousOn.continuousAt (vo.mem_nhds v0)
  have td : Tendsto (fun t : ℝ => t • c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • c) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := (0:ℝ)) |>.tendsto
  obtain ⟨t,tp,tu,tl,te,tdist⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      (td.eventually ((show ∀ᶠ w in 𝓝 (0:ℂ), g w ∈ L from ct xl).and
        (hc.and (φ.bound vo ng 0 v0)))))).exists
  have rad : coneRadius B (g (t • c)) = (1-t)*‖c‖ := by
    rw [te,norm_sub_rev,show c-t • c = (1-t) • c by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr tu)]
  refine ⟨g (t • c),tl,?_,?_⟩
  · rw [rad,e]; nlinarith
  rw [rad,e]
  apply lt_of_le_of_lt tdist
  rw [sub_zero]
  apply lt_of_le_of_lt ((stretch 1 (1/K)).le_opNorm _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp]
  linarith [mul_pos tp cp]

variable [CompactSpace X] [ConnectedSpace X]

/-- A maximum principle gives one radial modulus of continuity for all
tests. It applies at a zero, a simple pole and an ordinary point. -/
theorem cone_test_bound (nz : ∃ x, x ∉ q.zeroLocus) (B : ConeCoordinate q p) (K : ℝ) :
    ∀ᶠ x in 𝓝 p, ∀ φ : FlatTest q K,
      dist (φ.val p) (φ.val x) ≤ (‖stretch 1 (1/K)‖+1) * coneRadius B x := by
  obtain ⟨L,r,rp,lp,lc,src,reg,inside⟩ := cone_cutoff nz B
  let ρ := coneRadius B
  let b := Real.sqrt r / 2
  have bp : 0 < b := by unfold b; positivity
  let T := L ∩ ρ ⁻¹' Iic b
  have ct : ContinuousOn ρ L := (coneRadius_cont B).mono src
  have tc : IsCompact T := lc.of_isClosed_subset
    (ct.preimage_isClosed_of_isClosed lc.isClosed isClosed_Iic) inter_subset_left
  have tn : T ∈ 𝓝 p :=
    inter_mem lp (ct.continuousAt lp (ge_mem_nhds (show ρ p < b from (coneRadius_zero B).trans_lt bp)))
  filter_upwards [tn] with x hx φ
  let A := ‖stretch 1 (1/K)‖ + 1
  let G := fun y => dist (φ.val p) (φ.val y) - A*ρ y
  have cg : ContinuousOn G T :=
    (continuous_dist.comp_continuousOn
      (continuousOn_const.prodMk φ.ct.continuousOn)).sub (continuousOn_const.mul (ct.mono inter_subset_left))
  obtain ⟨y,hy,mx⟩ := tc.exists_isMaxOn ⟨x,hx⟩ cg
  suffices G y ≤ 0 from sub_nonpos.mp ((mx hx).trans this)
  by_cases yp : y = p
  · simp [G,yp,ρ,coneRadius_zero]
  have small : ‖B.squaredCoord y‖ < r := by
    have le : Real.sqrt ‖B.squaredCoord y‖ ≤ Real.sqrt r / 2 := hy.2
    exact (Real.sqrt_lt_sqrt_iff (norm_nonneg _)).mp
      (lt_of_le_of_lt le (half_lt_self (Real.sqrt_pos.mpr rp)))
  obtain ⟨z,zl,lt,d⟩ := closer_radius B (src hy.1) (reg _ hy.1 yp) yp φ (inside _ hy.1 small)
  have m := mx (show z ∈ T from ⟨zl,lt.le.trans hy.2⟩)
  change dist (φ.val p) (φ.val z) - A*ρ z ≤ dist (φ.val p) (φ.val y) - A*ρ y at m
  change dist (φ.val y) (φ.val z) < A * (ρ y - ρ z) at d
  exfalso
  linarith [dist_triangle_right (φ.val p) (φ.val y) (φ.val z)]
end Teichmuller.Hubbard
