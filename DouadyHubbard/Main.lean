/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Section08
public import DouadyHubbard.Section108
public import Foundations.TeichmullerSpaces.AdaptedMetric

@[expose] public section
open HyperbolicSurface.Representatives
/-! # DH Theorem 1, pp. 266 and 288

The last step uses the gap at the *earlier* point. The curve giving a
large weight at the later point is also in the earlier selected family
by 7.2. This avoids silently identifying the two lowest gaps.
-/
open Surface Thurston Set Filter Topology Function
open scoped Thurston.Sphere
noncomputable section
namespace DouadyHubbard
open Surface

private theorem orbit_bound {X : Type*} [MetricSpace X] {f : X → X}
    (lip : LipschitzWith 1 f) (x : X) (i m : ℕ) :
    dist (f^[i] x) (f^[i+m] x) ≤ (m : ℝ) * dist x (f x) := by
  have step (n : ℕ) : dist (f^[n] x) (f^[n+1] x) ≤ dist x (f x) := by
    rw [iterate_succ_apply]
    simpa using (lip.iterate n).dist_le_mul x (f x)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact (dist_triangle _ (f^[i+m] x) _).trans (add_le_add ih (step _))

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S)

local instance mainMetric : MetricSpace (TeichmullerSpace S F.P) := teichMetric F
local instance mainTopology : TopologicalSpace (Moduli F) := moduliTopology F

/-- Bounded weights give compact closure of the projected orbit. This is
not a claim that the original orbit lies in a compact Teichmüller set. -/
theorem projection_of_bounded (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    (B : ℝ) (h : ∀ i : ℕ, W (F.sigma^[i] x) ≤ B) : CompactProjection F x := by
  let _ := External.moduli_hausdorff F
  obtain ⟨K, hk, pre⟩ := proposition_7_3_b (P := F.P) F.sphere F.pcf hp (teichMetric_dist F) B
  have hk' : IsCompact (X := Moduli F) K := hk
  exact hk'.closure_of_subset (by rintro _ ⟨i, rfl⟩; exact (pre _).mp (h i))

/-- Quantitative nondegeneration. The power depends only on degree and
number of marks. Given a displacement bound D, the same constant works
for all maps and all initial structures. This argument does not require
a hyperbolic orbifold, a fixed point or convergence in Teichmüller space. -/
theorem uniform_orbit_bound (d p : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ D : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ConnectedSpace X] [CompactSpace X] [ChartedSpace Plane X] [OrientedSurface X]
        (G : ThurstonMap X), G.degree = d → G.P.ncard = p → 3 ≤ G.P.ncard →
        letI := teichMetric G
        ∀ x : TeichmullerSpace X G.P, dist x (G.sigma x) ≤ D → ¬ HasObstruction G →
          ∀ i : ℕ, W (G.sigma^[i] x) ≤ max C (W x) + 2 * ((m : ℝ) * D) := by
  classical
  obtain ⟨m, hm, hc⟩ := proposition_8_2 d p
  refine ⟨m, hm, fun D => ?_⟩
  obtain ⟨C, hC, decay⟩ := hc D
  refine ⟨C, hC, ?_⟩
  intro X _ _ _ _ _ _ _ G deg marks hp
  let := teichMetric G
  intro x hd clear idx
  have hd0 := dist_nonneg.trans hd
  let T := max C (W x) + 2 * ((m : ℝ) * D)
  have tp : 0 ≤ T := add_nonneg (hC.trans (le_max_left _ _)) (by positivity)
  by_contra! bad
  have ex : ∃ i, T < W (G.sigma^[i] x) := ⟨idx, bad⟩
  let i := Nat.find ex
  have hi : T < W (G.sigma^[i] x) := Nat.find_spec ex
  have earlier : ∀ k < i, W (G.sigma^[k] x) ≤ T :=
    fun k hk => le_of_not_gt (Nat.find_min ex hk)
  have lip := sigma_nonexpanding G
  have distW (u v : TeichmullerSpace X G.P) : W v - W u ≤ 2 * dist u v := by
    rw [teichMetric_dist G u v]
    exact (abs_sub_le_iff.mp (proposition_7_3_a (P := G.P) G.sphere G.pcf hp u v)).2
  have mi : m ≤ i := by
    by_contra! h
    have h' := (orbit_bound lip x 0 i).trans
      (mul_le_mul (Nat.cast_le.mpr h.le) hd dist_nonneg (by positivity))
    simp only [Nat.zero_add, iterate_zero_apply] at h'
    unfold T at hi
    linarith [distW x (G.sigma^[i] x), le_max_right C (W x)]
  let k := i - m
  let u := G.sigma^[k] x
  let v := G.sigma^[i] x
  have eq : k + m = i := Nat.sub_add_cancel mi
  have before : W u ≤ T := earlier k (by omega)
  have close : dist u v ≤ (m : ℝ) * D := by
    have h := orbit_bound lip x k m
    rw [eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have move : dist u (G.sigma u) ≤ D := by
    unfold u
    rw [← iterate_succ_apply' G.sigma k x, iterate_succ_apply]
    exact le_trans (by simpa using (lip.iterate k).dist_le_mul x (G.sigma x)) hd
  have large : C < W u := by
    change T < W v at hi
    unfold T at hi
    linarith [distW u v, le_max_left C (W x)]
  obtain ⟨b,n,Γ,_,bc,sel,top,drop⟩ := decay X G deg marks hp u move large
  refine clear ⟨n, Γ, le_of_not_gt fun small => ?_⟩
  have decrease := drop small
  have uv : G.sigma^[m] u = v := by
    unfold u v
    rw [← iterate_add_apply, Nat.add_comm, eq]
  rw [uv, top] at decrease
  obtain ⟨_, ⟨A, ha, rfl⟩, high⟩ := above_threshold v tp hi
  change T ≤ logWeight v A at high
  have changeA := (abs_sub_le_iff.mp
    (proposition_7_2_simple (P := G.P) G.sphere G.pcf hp ha u v)).2
  rw [← teichMetric_dist G u v] at changeA
  have chosen : b ≤ logWeight u A := by
    unfold T at high
    linarith [le_max_left C (W x)]
  obtain ⟨j, hj⟩ := sel.2 A ha chosen
  have w : logWeight v A ≤ curveMax Γ.toMulticurve v :=
    (isotopic_weight hj v).le.trans (le_curveMax Γ.toMulticurve v j)
  exact (decrease.trans_le before).not_ge (high.trans w)

/-- A single upper bound works for all iterates, including the initial point. -/
theorem bounded_of_no_obstruction (hp : 3 ≤ F.P.ncard) (clear : ¬ HasObstruction F)
    (x : TeichmullerSpace S F.P) : ∃ B : ℝ, ∀ i : ℕ, W (F.sigma^[i] x) ≤ B := by
  obtain ⟨m, _, bound⟩ := uniform_orbit_bound F.degree F.P.ncard
  obtain ⟨C, _, h⟩ := bound (dist x (F.sigma x))
  exact ⟨_, h S F rfl rfl hp x le_rfl clear⟩

/-- End of the nondegeneration argument, before using any part of §5. -/
theorem compact_of_no_obstruction (hp : 3 ≤ F.P.ncard) (clear : ¬ HasObstruction F)
    (x : TeichmullerSpace S F.P) : CompactProjection F x := by
  obtain ⟨B, h⟩ := bounded_of_no_obstruction F hp clear x
  exact projection_of_bounded F hp x B h

/-- If one projected orbit fails to have compact closure, the map has
a Thurston obstruction. No condition on the orbifold is needed. -/
theorem obstruction_of_noncompact (hp : 3 ≤ F.P.ncard)
    (x : TeichmullerSpace S F.P) (escape : ¬ CompactProjection F x) : HasObstruction F :=
  Classical.byContradiction fun clear => escape (compact_of_no_obstruction F hp clear x)

/-- Only here is Proposition 5.1 needed to deduce the obstruction from
failure of the fixed-point condition. -/
theorem obstruction_of_no_fixed_point (hyp : F.HyperbolicOrbifold)
    (no : ¬ ∃ y, IsFixedPt F.sigma y) : HasObstruction F := by
  obtain ⟨x⟩ := teich_nonempty F
  apply obstruction_of_noncompact F (ThurstonMap.three_marks hyp) x
  intro compact
  obtain ⟨y, hy⟩ := (proposition_5_1 F hyp x).1.mpr compact
  exact no ⟨y, ((proposition_5_1 F hyp x).2 y hy).1⟩

/-- DH Proposition 2.3, p. 268. Uniformize the marked surface at a fixed
point to obtain a rational realization in the given equivalence class. -/
theorem proposition_2_3 :
    RationalRealization F ↔ ∃ y, IsFixedPt F.sigma y :=
  F.rational_iff_fixedPoint (External.genusZeroUniformization F)

/-- DH Theorem 1, existence criterion (pp. 266, 288).
On the rational representative apply Hubbard Volume II, Theorem 10.8.2
(the forward-invariant annular locus) to every stable family.
For the converse, the projected orbit has compact closure by §§7–8 and the
original orbit converges by Proposition 5.1. Proposition 2.3 finishes the argument. -/
theorem theorem_1_criterion (hyp : F.HyperbolicOrbifold) :
    RationalRealization F ↔ ∀ (n : ℕ) (Γ : StableMulticurve F n), Γ.radius < 1 := by
  rw [← noObstruction_iff F]
  constructor
  · intro h
    obtain ⟨B, hol, ⟨D⟩⟩ := F.rational_iff_equivalent_holomorphic.mp h
    have fix := Thurston.Sphere.fixed_basepoint B hol
    exact mt D.obstruction_iff.mp ((noObstruction_iff B).mpr fun _ Γ =>
      (Section108.theorem_10_8_2 (Γ := Γ) _ fix).2 (D.hyperbolic.mp hyp))
  · intro clear
    apply (proposition_2_3 F).mpr
    by_contra no
    exact clear (obstruction_of_no_fixed_point F hyp no)

/-- The orbit of a fixed point is constant. The uniqueness clause of
DH Proposition 5.1 therefore identifies any two fixed points. -/
theorem unique_fixed_point (hyp : F.HyperbolicOrbifold) :
    ∀ x y, IsFixedPt F.sigma x → IsFixedPt F.sigma y → x = y := by
  intro x y hx hy
  have conv : Tendsto (fun n : ℕ => F.sigma^[n] y) atTop (𝓝 y) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hy.iterate n).eq.symm)
  exact ((proposition_5_1 F hyp y).2 y conv).2 x hx

/-- DH Theorem 1, pp. 266 and 288. The spectral criterion gives existence.
The remark after Proposition 2.3 transfers fixed-point uniqueness to
uniqueness up to Möbius conjugacy. -/
theorem theorem_1 : Characterization ∧ Rigidity := by
  constructor
  · intro X _ _ _ _ _ _ _ G hyp
    exact (theorem_1_criterion G hyp).trans (noObstruction_iff G).symm
  · intro X _ _ _ _ _ _ _ G hyp R T r t
    exact ThurstonMap.rigidity_of_unique_fixedPoint hyp (unique_fixed_point G hyp) r t

/-! ## Optional compatibility with the general dynamical reduction

Theorem 1 above uses the Teichmüller metric throughout. The following
separate result supplies an auxiliary metric for the older interface.
-/

/-- The global strictness clause asks for some metric. Construct one
from local contraction and nonexpansion. For the orbit clause we
use an actual fixed point, so no transfer of convergence between
metrics is required. -/
theorem pullbackDynamics : PullbackDynamics := by
  intro X _ _ _ _ _ _ _ G hyp
  let := teichMetric G
  let := (External.pure_cover G).1
  have lip := sigma_nonexpanding G
  have lip' : LipschitzWith 1 (G.sigma ∘ G.sigma) := by simpa using lip.comp lip
  obtain ⟨m,strict⟩ := adapted_metric _ lip' (second_rate G hyp)
  refine ⟨m, ⟨2, by decide, strict⟩, ?_⟩
  intro clear
  have fix : ∃ y, IsFixedPt G.sigma y := by
    by_contra no
    exact clear (obstruction_of_no_fixed_point G hyp no)
  obtain ⟨y,hy⟩ := fix
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid X G.P) y
  let := m
  exact ⟨_, M, id, External.genusZeroUniformization G M, strictMono_id,
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hy.iterate n).eq.symm)⟩

end DouadyHubbard
