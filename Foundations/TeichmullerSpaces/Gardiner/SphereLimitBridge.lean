/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SphereAttainment
public import Foundations.TeichmullerSpaces.Gardiner.RelativeLimit
public import Foundations.Quasiconformal.Beltrami.AEFamily

@[expose] public section
open Surface Surface.FiniteType Surface.Isotopy Thurston Thurston.Sphere
open Surface.Beltrami Surface.SphereQuadratic Set Filter Topology MeasureTheory
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Teichmuller.Gardiner

/-- Once the limit of normalized solutions is positively marked, the
general sharp surface limit theorem gives the sharp norm bound on the
sphere. The a.e. convergence of coefficients is not a hypothesis. -/
theorem sphere_sharp_of_positive_limit (a : ℕ → Disk) (g : Y ≃ₜ Y)
    {r : ℝ} (rn : 0 ≤ r) (rl : r < 1) (ng : Normalized g)
    (pos : PositiveMarking g)
    (nl : Tendsto (fun n => ‖(a n).val‖) atTop (𝓝 r))
    (lim : Tendsto (fun n => (solution (a n)).val.toContinuousMap) atTop (𝓝 g.toContinuousMap)) :
    ∃ μ : Disk, ‖μ.val‖ ≤ r ∧ (solution μ).val = g := by
  have upper (s : ℝ) (rs : r < s) (sl : s < 1) :
      Surface.SphereQuadratic.RingQC ((1+s)/(1-s)) g := by
    have sp : 0 ≤ s := rn.trans rs.le
    have one : 1 ≤ (1+s)/(1-s) := (le_div_iff₀ (sub_pos.mpr sl)).mpr (by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (nl.eventually (gt_mem_nhds rs))
    have q (n : ℕ) : Surface.FiniteType.RingQC ((1+s)/(1-s)) (solution (a (n+N))).val := by
      let μ := a (n+N)
      have sub : ‖μ.val‖ ≤ s := (hN (n+N) (Nat.le_add_left _ _)).le
      have ml : ‖μ.val‖ < 1 := mem_ball_zero_iff.mp μ.property
      exact (solution_dilatation μ).1.toFT.mono
        ((div_le_div_iff₀ (sub_pos.mpr ml) (sub_pos.mpr sl)).mpr (by nlinarith))
    have l := lim.comp (tendsto_add_atTop_nat N)
    have b := Quasiconformal.Tensor.ring_sharp_limit (Homeomorph.refl Y) positiveId.oriented
      one q (fun n => (solution (a (n+N))).property.oriented) l pos.oriented
    exact Surface.SphereQuadratic.RingQC.ofFT b pos
  let s := (r+1)/2
  have rs : r < s := by dsimp [s]; linarith
  have sl : s < 1 := by dsimp [s]; linarith
  have b := upper s rs sl
  obtain ⟨k,kn,kl,choose⟩ := uniform_parameters b.1
  obtain ⟨μ,_,e⟩ := choose g ng b
  refine ⟨μ,?_,e.symm⟩
  by_contra! bad
  let t := (r+‖μ.val‖)/2
  have ml : ‖μ.val‖ < 1 := mem_ball_zero_iff.mp μ.property
  have rt : r < t := by dsimp [t]; linarith
  have tl : t < 1 := by dsimp [t]; linarith
  have z := upper t rt tl
  rw [e] at z
  have h := (solution_dilatation μ).2 z
  have h' := (div_le_div_iff₀ (sub_pos.mpr ml) (sub_pos.mpr tl)).mp h
  dsimp [t] at h'
  nlinarith

/-- Only the identity isotopy neighborhood is needed for the
normalized marked sphere's compactness and attainment step. -/
theorem sphere_attainment_of_identity_neighborhood {P : Set Y} (ref : Disk)
    (H : IdentityIsotopyNeighborhood Y P) :
    ∃ μ ∈ SphereMarkedFiber P ref, SphereMarkedMinimum P μ := by
  obtain ⟨a,g,r,rn,rl,ng,ha,_,nl,lower,lf,_⟩ := sphere_minimizing_subseq P ref
  have iso : SurfaceIsotopicRel g.toContinuousMap (solution ref).val.toContinuousMap P :=
    relative_isotopy_limit_of_identity_neighborhood H (fun n => (solution (a n)).val)
      g (solution ref).val ha lf (sphere_limit_mark_values ha lf)
  have pos : PositiveMarking g := by
    have p := Teichmuller.Hubbard.orientation_of_isotopic iso (solution ref).property.oriented
    exact (marking_iff _).mp p south (by exact Or.inl rfl)
  obtain ⟨μ,b,e⟩ := sphere_sharp_of_positive_limit a g rn rl ng pos nl lf
  have ig : μ ∈ SphereMarkedFiber P ref := by
    change SurfaceIsotopicRel (solution μ).val.toContinuousMap (solution ref).val.toContinuousMap P
    rwa [e]
  refine ⟨μ,ig,fun ω hω => b.trans (lower ω (hω.trans ig))⟩

/-- The normalized marked-sphere existence theorem, conditional solely
on the local relative identity isotopy neighborhood. Both analytic
limit and first-variation hypotheses have been discharged. -/
theorem sphere_existence_of_identity_neighborhood {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (ref : Disk) (H : IdentityIsotopyNeighborhood Y P) :
    ∃ μ ∈ SphereMarkedFiber P ref, SphereMarkedMinimum P μ ∧
      (μ.val = 0 ∨ ∃ q : Q P, area q = 1 ∧
        ∀ᵐ z : ℂ, μ.val z = (‖μ.val‖:ℂ) * phase (coeff q z)) := by
  obtain ⟨μ,ig,min⟩ := sphere_attainment_of_identity_neighborhood ref H
  refine ⟨μ,ig,min,?_⟩
  by_cases hz : μ.val = 0
  · exact Or.inl hz
  · exact Or.inr (sphere_unit_area_of_marked_minimum hp hi h0 h1 μ (norm_pos_iff.mpr hz) min)

end Teichmuller.Gardiner
end
