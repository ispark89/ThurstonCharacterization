/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.CollarCuts
public import Foundations.HyperbolicSurfaces.CoveringLines
public import Foundations.HyperbolicSurfaces.Collar.AffineDeck

@[expose] public section
/-! # Affine monodromy for a closed path

Center the disk cover at the initial point of a lift. A disk translation
to its endpoint followed by a change of frame produces the monodromy.
Conjugating its boundary fixed point to infinity gives affine coordinates.
-/
open Set
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Collar
open Polar Holonomy Complex

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Lift a loop to a holomorphic isometric half-plane coordinate in which
its endpoints are related by an affine deck transformation. -/
theorem normalize_loop
    (D : Cover Y) (f : ContinuousMap unitInterval Y) (hf : f 0 = f 1) :
    ∃ (q : ℂ → ℂ) (v : ContinuousMap unitInterval ℂ) (a b : ℝ),
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q halfPlane ∧ MapsTo q halfPlane halfPlane ∧
      (∀ z ∈ halfPlane, ∀ w ∈ halfPlane, planeDist (q z) (q w) = planeDist z w) ∧
      0 < a ∧ (∀ z ∈ halfPlane, D.proj (q ((a:ℂ)*z+b)) = D.proj (q z)) ∧
      (∀ s, v s ∈ halfPlane) ∧ (∀ s, D.proj (q (v s)) = f s) ∧ v 1 = (a:ℂ)*v 0 + b := by
  obtain ⟨c,hc,ec⟩ := D.onto (f 0)
  let p := D.proj ∘ uncay c
  obtain ⟨cov,hol⟩ := LiftLines.centered D hc
  have at_zero : p 0 = f 0 := by simpa [p,uncay] using ec
  obtain ⟨u,proj,_⟩ := cov.exists_path_lifts f ⟨0,origin⟩ at_zero.symm
  have pr (s) : p (u s) = f s := congrFun proj s
  obtain ⟨m,deck,last⟩ := same_fiber cov hol (u 1).property (u 0).property
    ((pr 1).trans (hf.symm.trans (pr 0).symm))
  obtain ⟨k,a,b,hk,ha,affine⟩ := normal deck.1 (deck.trace cov)
  have hi : 0 < I.im := by simp
  have inside' (s) : normSq (conj k * (u s).val) < 1 := by
    rw [map_mul,normSq_conj,hk,one_mul]
    exact inside.mp (u s).property
  let v : ContinuousMap unitInterval ℂ := {
    toFun := fun s => uncay I (conj k * (u s).val)
    continuous_toFun := by
      have h : ∀ s, 1 - conj k * (u s).val ≠ 0 := fun s => disk_denom (inside' s)
      unfold uncay
      fun_prop (disch := assumption) }
  have upper (s) : v s ∈ halfPlane := uncay_upper hi (inside' s)
  have undo (s) : k * cay I (v s) = (u s).val := by
    change k * cay I (uncay I _) = _
    rw [cay_uncay hi (inside' s),← mul_assoc,mul_conj,hk,ofReal_one,one_mul]
  refine ⟨changeBase I c k,v,a,b,(changeBase_diff hi hk).mdifferentiableOn,
    changeBase_on hi hc hk,fun _ hz _ hw => changeBase_dist hi hc hk hz hw,ha,?_,upper,?_,?_⟩
  · intro z hz
    change p (k * cay I _) = p (k * cay I z)
    rw [← affine z hz]
    exact deck.2 _ (inside.mpr (rotate_disk hi hk hz))
  · intro s
    change p (k * cay I (v s)) = f s
    rw [undo,pr]
  · have hz : 0 < ((a:ℂ)*v 0 + b).im := by
      simpa using mul_pos ha (show 0 < (v 0).im from upper 0)
    have eq := affine (v 0) (upper 0)
    rw [undo,last,← undo 1] at eq
    have nz : k ≠ 0 := normSq_pos.mp (hk.symm ▸ one_pos)
    have H := congrArg (uncay I) (mul_left_cancel₀ nz eq)
    rwa [uncay_cay hi (upper 1),uncay_cay hi hz] at H

end Surface.Collar
end
