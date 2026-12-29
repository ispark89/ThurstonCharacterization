/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GridLines

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

open Grid

/-- Pass from finite endpoint and periodic chains to arbitrary continuous
homotopies. Only the last edge needs a length bound. -/
theorem ShorteningAtlas.minimizing [CompactSpace X] [ConnectedSpace X]
    (nz : ∃ x, x ∉ q.zeroLocus) (kp : 0 < K) (atlas : ShorteningAtlas q K) :
    MinimizingRows q (canonicalModel nz kp).restrict := by
  intro J R _ y hy H init boundary
  let F := fun u => (H u).val
  have cf : Continuous F := continuous_subtypeVal.comp H.continuous
  obtain ⟨B,loc,ch⟩ := atlas (range F) (isCompact_range cf)
    (Set.disjoint_left.mpr (by rintro _ ⟨u,rfl⟩; exact (H u).property))
  obtain ⟨r,rp,row⟩ := R.grid_row (A := range F) B hy (fun s => ⟨(0,s),congrArg Subtype.val (init s)⟩) ch
  let D := canonicalModel nz kp
  let E := D.e ∘ F
  have ct : Continuous E := D.e.continuous.comp cf
  obtain ⟨δ,dp,pair⟩ := uniform_germ (fun a b : unitInterval × unitInterval =>
      B.d (F a) (F b) ≤ dist (E a) (E b) ∧ B.d (F a) (F b) ≤ B.ρ/2) (by
    intro x
    obtain ⟨U,un,le⟩ := loc _ (mem_range_self x)
    have sm : (0:ℝ) < B.ρ/4 := by linarith [B.pos]
    refine ⟨F ⁻¹' U ∩ E ⁻¹' Metric.ball (E x) (B.ρ/4),inter_mem (cf.continuousAt un)
      (ct.continuousAt (Metric.ball_mem_nhds _ sm)),?_⟩
    rintro a ⟨ha,aa⟩ b ⟨hb,bb⟩
    have l : B.d (F a) (F b) ≤ dist (E a) (E b) := le _ ha _ hb
    have da : dist (E a) (E x) < B.ρ/4 := aa
    have db : dist (E b) (E x) < B.ρ/4 := bb
    exact ⟨l,by linarith [dist_triangle_right (E a) (E b) (E x)]⟩)
  obtain ⟨N,n,small⟩ := fine (lt_min dp rp)
  have np : 0 < N := by omega
  have st : 1/(N:ℝ) < δ := (div_lt_div_of_pos_right one_lt_two
    (by positivity : 0 < (N:ℝ))).trans (lt_min_iff.mp small).1
  let g := fun t i => F (pt N t,pt N i)
  have hor (t i : ℕ) (hi : i < N) := pair (pt N t,pt N i) (pt N t,pt N (i+1))
    (by simp only [Prod.dist_eq,dist_self,step hi,max_lt_iff]; exact ⟨dp,st⟩)
  have vert (t : ℕ) (ht : t < N) (i : ℕ) (_ : i ≤ N) :
      B.d (g t i) (g (t+1) i) ≤ B.ρ/2 :=
    (pair (pt N t,pt N i) (pt N (t+1),pt N i) (by simp only [Prod.dist_eq,dist_self,step ht,max_lt_iff]; exact ⟨st,dp⟩)).2
  have eq : (fun i => (R.row y hy (pt N i)).val) = g 0 := by
    funext i
    simp only [g,F,start np,init]
  have line := row N n (lt_min_iff.mp small).2
  dsimp only at line
  rw [eq] at line
  have cmp : B.len N (g 0) ≤ B.len N (g N) := by
    cases cy : R.cylinder with
    | true =>
      simp only [cy,↓reduceIte] at boundary
      exact B.periodic_shortest g n (fun t _ => ⟨fun i hi => (hor t i hi).2,
        by simp only [g,F,start np,last np,boundary]⟩) vert line.2.1 (by rw [← eq]; exact line.2.2 cy)
    | false =>
      simp only [cy,Bool.false_eq_true,↓reduceIte] at boundary
      have hv (t : ℕ) : B.valid N (g t) := fun i hi => (hor t i hi).2.trans (half_le_self B.pos.le)
      apply B.shortest (hv 0) line.2.1
      refine B.chain_gen g (fun t ht => ⟨hv t,hv _,?_,?_,fun i hi =>
        (vert t ht i hi).trans (half_le_self B.pos.le)⟩)
      · simp only [g,F,start np,fun t => (boundary t).1]
      · simp only [g,F,last np,fun t => (boundary t).2]
  rw [line.1] at cmp
  apply (ENNReal.ofReal_le_ofReal cmp).trans
  unfold ShorteningData.len
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => B.nonneg _ _)]
  refine le_trans ?_ (eVariationOn.sum_le (n := N) (mono N) (fun _ => trivial))
  apply Finset.sum_le_sum
  intro i hi
  rw [edist_dist,dist_comm]
  apply ENNReal.ofReal_le_ofReal
  have le := (hor N i (Finset.mem_range.mp hi)).1
  unfold g
  rw [last np] at le ⊢
  exact le

end Teichmuller.Hubbard
