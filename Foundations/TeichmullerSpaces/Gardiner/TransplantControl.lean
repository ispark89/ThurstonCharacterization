/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothPointMotion

/-!
# Compact-open control under transplantation

When the support stays inside a fixed compact part of the chart target,
each compact-open condition on the surface pulls back to one condition in
the plane. The transplanted homeomorphism is the identity on the remaining
part of the test set.
-/

@[expose] public section
open Set Filter Topology
namespace Teichmuller.Gardiner

/-- A sufficiently small plane motion with support in `K` transplants to
a surface motion in any prescribed compact-open neighborhood of the identity. -/
theorem controlled_transplant {X : Type} [TopologicalSpace X] [T2Space X]
    (c : OpenPartialHomeomorph X ℂ) {K : Set ℂ}
    (cp : IsCompact K) (sub : K ⊆ c.target) {U : Set C(X,X)}
    (hu : U ∈ 𝓝 (Homeomorph.refl X).toContinuousMap) :
    ∃ V ∈ 𝓝 (Homeomorph.refl ℂ).toContinuousMap, ∀ f : ℂ ≃ₜ ℂ,
      f.toContinuousMap ∈ V → (∀ z ∉ K, f z = z) →
      ∃ g : X ≃ₜ X, g.toContinuousMap ∈ U ∧
        (∀ p ∈ c.source, g p = c.symm (f (c p))) ∧ ∀ p ∉ c.symm '' K, g p = p := by
  obtain ⟨T,tf,ht,inc⟩ := ContinuousMap.mem_nhds_iff.mp hu
  let := tf.fintype
  have kp := cp.image_of_continuousOn (c.symm.continuousOn.mono sub)
  have ks : c.symm '' K ⊆ c.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_target (sub hz)
  have ev : ∀ᶠ a : C(ℂ,ℂ) in 𝓝 (Homeomorph.refl ℂ).toContinuousMap, ∀ j : T,
      MapsTo a (c '' (j.val.1 ∩ c.symm '' K)) (c.target ∩ c.symm ⁻¹' j.val.2) := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨dc,wo,dw⟩ := ht _ _ j.property
    have ic := (dc.inter_right kp.isClosed).image_of_continuousOn
      (c.continuousOn.mono (inter_subset_right.trans ks))
    apply ContinuousMap.eventually_mapsTo ic (c.isOpen_inter_preimage_symm wo)
    rintro _ ⟨p,⟨hp,hk⟩,rfl⟩
    refine ⟨c.map_source (ks hk), ?_⟩
    change c.symm (c p) ∈ j.val.2
    rw [c.left_inv (ks hk)]
    exact dw hp
  refine ⟨_,ev,?_⟩
  intro f hf off
  obtain ⟨g,on,away⟩ := transplant c f cp sub off
  refine ⟨g,inc ?_,on,away⟩
  intro D W hw p hp
  change g p ∈ W
  by_cases hk : p ∈ c.symm '' K
  · rw [on _ (ks hk)]
    exact (hf ⟨(D,W),hw⟩ (mem_image_of_mem c ⟨hp,hk⟩)).2
  · rw [away p hk]
    exact (ht D W hw).2.2 hp

end Teichmuller.Gardiner
