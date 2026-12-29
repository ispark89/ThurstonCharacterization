/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SphereSubmersion
public import Foundations.TeichmullerSpaces.Gardiner.ExistenceAssembly
@[expose] public section
open Surface Surface.FiniteType Surface.Disk Surface.Isotopy
open Set Filter Topology Function Thurston Thurston.Sphere Surface.Beltrami Surface.SphereQuadratic
open scoped Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.AhlforsBers (actualSolution zero_solution_map normalizedSolution_joint_continuous)

theorem solutionMap_tendsto_id :
    Tendsto (fun μ : Coeff => (solutionMap μ).val.toContinuousMap) (𝓝 0)
      (𝓝 (Homeomorph.refl Y).toContinuousMap) := by
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K cp U op maps
  have h : ∀ᶠ μ : Coeff in 𝓝 0, ∀ y ∈ K, (solutionMap μ).val y ∈ U := by
    apply cp.eventually_forall_of_forall_eventually
    intro y hy
    apply (normalizedSolution_joint_continuous 0 (by simp) y).eventually
    apply op.eventually_mem
    change (solutionMap 0).val y ∈ U
    rw [zero_solution_map]
    exact maps hy
  exact h.mono fun _ m _ hy => m _ hy

variable {P : Set Y} {ι : Type}

theorem position_fiber (hp : P.Finite) (w : ι → ℂ)
    (marked : ∀ i, (w i : Y) ∈ P)
    (labels : ∀ y ∈ P, y = ((0:ℂ):Y) ∨ y = ((1:ℂ):Y) ∨ y = ∞ ∨ ∃ i, y = (w i : Y)) :
    ∀ᶠ μ : Coeff in 𝓝 0, position w μ = position w 0 ↔
      SurfaceIsotopicRel (solutionMap μ).val.toContinuousMap (Homeomorph.refl Y).toContinuousMap P := by
  have H : IdentityIsotopyNeighborhood Y P := by
    obtain ⟨D,cv,ov,mark⟩ := marked_sphere_cell_decomposition_with_incidence hp
      ⟨Homeomorph.refl Y⟩
    obtain ⟨G,hG,gs⟩ := (mark false).2
    exact identity_isotopy_neighborhood_of_narrow_boundaries D cv ov
      (fun i y hy => Or.inl ((mark i).1 hy)) hp G (inter_subset_left.trans hG) gs
      (fun L B O a _ _ bm mid => narrowBoundaryPartitions_of_mid L B O a bm mid)
  obtain ⟨U,hu,iso⟩ := H
  filter_upwards [solutionMap_tendsto_id hu,Metric.ball_mem_nhds (0:Coeff) one_pos] with μ hm hs
  have norm := (at_center μ hs).2
  constructor
  · intro eq
    apply iso _ hm
    intro y hy
    rcases labels y hy with rfl|rfl|rfl|⟨i,rfl⟩
    · exact norm.1
    · exact norm.2.1
    · exact norm.2.2
    have hz : position w 0 i = w i := by
      change south ((solutionMap 0).val (w i)) = _
      rw [zero_solution_map]
      exact south_coe _
    have hi : position w μ i = w i := (congrFun eq i).trans hz
    exact (south.left_inv (finite_image norm.2.2 (w i))).symm.trans
      (congrArg (fun z : ℂ => (z:Y)) hi)
  · rintro ⟨h,_⟩
    funext i
    have eq : (solutionMap μ).val (w i) = (w i : Y) :=
      (h.eq_fst 0 (marked i)).symm.trans (h.eq_snd 0 (marked i))
    change south ((solutionMap μ).val (w i)) = south ((solutionMap 0).val (w i))
    rw [eq,zero_solution_map]
    rfl


/-- Realize the given tangent by a single curve in the exact marked fiber. -/
theorem sphere_kernel_curve (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (η : Coeff) (ann : ∀ q : Q P, sphereTest η q = 0) :
    ∃ γ : ℝ → Coeff, γ 0 = 0 ∧ HasDerivAt γ η 0 ∧ ∀ᶠ t in 𝓝 0,
      ‖γ t‖ < 1 ∧ SurfaceIsotopicRel (solutionMap (γ t)).val.toContinuousMap
        (Homeomorph.refl Y).toContinuousMap P := by
  classical
  let J := ((nodes hp).erase 0).erase 1
  let w : ↥J → ℂ := Subtype.val
  have hw (i : ↥J) : w i ∈ nodes hp :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase i.property)
  have w0 (i : ↥J) : w i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase i.property)).1
  have w1 (i : ↥J) : w i ≠ 1 := (Finset.mem_erase.mp i.property).1
  have onto : Surjective ((positionD w).restrictScalars ℝ) := by
    intro b
    obtain ⟨v,h⟩ := smooth_velocity_onto hp hi h0 h1 (finite_empty : (∅ : Set Y).Finite)
      w Subtype.val_injective hw w0 w1 b
    exact ⟨v.val,funext fun i => (positionD_apply w v.val i).trans (h i)⟩
  have ker : (positionD w).restrictScalars ℝ η = 0 := by
    funext i
    change positionD w η i = 0
    rw [positionD_apply,rayVelocity]
    unfold normalizedKernel
    rw [normalized_kernel_zero hp hi h0 h1 (hw i) η ann,mul_zero]
  obtain ⟨γ,g0,d,e⟩ := kernel_curve ((position_strict w).restrictScalars ℝ) onto η ker
  have labels : ∀ y ∈ P, y = ((0:ℂ):Y) ∨ y = ((1:ℂ):Y) ∨ y = ∞ ∨ ∃ i, y = (w i : Y) := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact Or.inr (Or.inr (Or.inl rfl))
    | coe z =>
      by_cases a : z = 0
      · exact Or.inl (by rw [a])
      by_cases b : z = 1
      · exact Or.inr (Or.inl (by rw [b]))
      exact Or.inr (Or.inr (Or.inr ⟨⟨z,Finset.mem_erase.mpr
        ⟨b,Finset.mem_erase.mpr ⟨a,(mem_nodes hp z).mpr hy⟩⟩⟩,rfl⟩))
  have t : Tendsto γ (𝓝 0) (𝓝 0) := g0 ▸ d.continuousAt.tendsto
  refine ⟨γ,g0,d,?_⟩
  filter_upwards [e,t.eventually (position_fiber hp w (fun i =>
    (mem_nodes hp _).mp (hw i)) labels),t (Metric.ball_mem_nhds (0:Coeff) one_pos)]
    with x a h b
  exact ⟨mem_ball_zero_iff.mp b,h.mp a⟩


/-- Smooth-field formulation for arbitrary normalized solution choices
and any coordinate germ reading off the free marked positions. -/
theorem smooth_position_chart [Fintype ι] {E : Set Y}
    (hp : P.Finite) (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (fe : E.Finite) (w : ι → ℂ) (inj : Injective w)
    (hw : ∀ i, w i ∈ nodes hp) (w0 : ∀ i, w i ≠ 0) (w1 : ∀ i, w i ≠ 1)
    (card : Fintype.card ι = P.ncard - 3)
    (u : fields E → SphereMarking Y)
    (sol : ∀ᶠ v in 𝓝 0, Solves v.val (u v).val ∧ Normalized (u v).val)
    (F : fields E → ι → ℂ)
    (readout : ∀ᶠ v in 𝓝 0, ∀ i, F v i = south ((u v).val (w i))) :
    (∃ L, HasStrictFDerivAt F (L : fields E →L[ℂ] (ι → ℂ)) 0 ∧ Surjective L) ∧
    ∀ L : fields E →L[ℂ] (ι → ℂ), HasStrictFDerivAt F L 0 →
      letI := sphereNormedGroup hp
      letI := sphereNormedSpace hp
      ∃ e : (ι → ℂ) ≃L[ℂ] (Q P →L[ℂ] ℂ), ∀ v : fields E, ∀ q : Q P,
        (e (L v) q).re = 2 * test q v.val 1 := by
  have eq : F =ᶠ[𝓝 0] (fun v : fields E => position w v.val) := by
    filter_upwards [sol,readout,Metric.ball_mem_nhds (0 : fields E) one_pos] with v h r s
    let μ : Disk := ⟨v.val,mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp s)⟩
    have e : (u v).val = (solutionMap v.val).val := unique_solution (μ := μ) h.1 h.2
    funext i
    rw [r i,e]
    rfl
  constructor
  · obtain ⟨L,d,s⟩ := normalized_submersion hp hi h0 h1 fe w inj hw w0 w1
    exact ⟨L,d.congr_of_eventuallyEq eq.symm,s⟩
  · intro L d
    have e : L = (positionD w).comp (fields E).subtypeL :=
      (d.congr_of_eventuallyEq eq).hasFDerivAt.unique
        ((position_strict w).comp (0 : fields E) (fields E).subtypeL.hasStrictFDerivAt).hasFDerivAt
    obtain ⟨a,h⟩ := normalized_cotangent hp hi h0 h1 w inj hw w0 w1 card
    subst L
    exact ⟨a,fun v => h v.val⟩

end Teichmuller.Gardiner
end
