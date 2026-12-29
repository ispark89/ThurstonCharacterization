/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinExact
@[expose] public section
open Surface.Separation
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Thurston.Sphere Pants
open Metric
def shortBand := {a : Circle × I | a.2 ≠ 1}

theorem sleeve_model :
    ∃ (C : Set Y) (p q : Y) (k : ContinuousMap (Circle × I) Y),
      Nonempty (C ≃ₜ Circle) ∧ p ∈ Cᶜ ∧ q ∈ Cᶜ ∧
      k '' shortBand = sleeve C p q ∧ range (fun z => k (z,0)) = C ∧
      ∀ a ∈ shortBand, ∀ b, k a = k b → a = b := by
  let j (z : Circle) : Y := OnePoint.some z.val
  have cj : Continuous j := OnePoint.continuous_coe.comp continuous_subtypeVal
  have ij : Injective j := OnePoint.coe_injective.comp Subtype.val_injective
  let C := range j
  have hc : Nonempty (C ≃ₜ Circle) := ⟨(cj.isClosedEmbedding ij).isEmbedding.toHomeomorph.symm⟩
  obtain ⟨p,hp,r,hr,ne⟩ := separation_of_sphere (Homeomorph.refl _) ∅ C hc (disjoint_empty _)
  change r ∉ side C p at ne
  obtain ⟨f,cf,_,fi,ball,bd⟩ := side_disk_chart hc hr
  let q := f 0
  have qr : q ∈ side C r := by rw [← ball]; exact ⟨0,mem_ball_self one_pos,rfl⟩
  have qn : q ∉ side C p := fun h => ne ((same qr h) ▸ mem_connectedComponentIn hr)
  let u (a : Circle × I) : ℂ := (1-a.2.val) • (a.1:ℂ)
  have norm (a) : ‖u a‖ = 1-a.2.val := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr a.2.property.2),Circle.norm_coe,mul_one]
  let k : C(Circle × I,Y) := ⟨f ∘ u,cf.comp (by unfold u; fun_prop)⟩
  have pos (a) (h : a ∈ shortBand) : 0 < 1-a.2.val :=
    sub_pos.mpr (lt_of_le_of_ne a.2.property.2 (fun e => h (Subtype.ext e)))
  refine ⟨C,p,q,k,hc,hp,side_sub _ _ qr,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      constructor
      · intro h
        change f (u a) ∈ side C p at h
        rcases (show ‖u a‖ ≤ 1 by rw [norm]; linarith [a.2.property.1]).lt_or_eq with l|l
        · have m : f (u a) ∈ side C r := by
            rw [← ball]; exact ⟨_,by rw [mem_ball,dist_zero_right]; exact l,rfl⟩
          exact ne ((same m h) ▸ mem_connectedComponentIn hr)
        · apply side_sub _ _ h
          rw [← bd]; exact ⟨_,mem_sphere_zero_iff_norm.mpr l,rfl⟩
      · intro eq
        have z : u a = 0 := fi eq
        exact (norm_pos_iff.mp ((norm a).symm ▸ pos a ha)) z
    · rintro ⟨h,n⟩
      have ex : ∃ x : ℂ, ‖x‖ ≤ 1 ∧ f x = y := by
        by_cases m : y ∈ C
        · rw [← bd] at m
          obtain ⟨x,hx,e⟩ := m
          exact ⟨x,(mem_sphere_zero_iff_norm.mp hx).le,e⟩
        · have b := two_of_circle hc hp hr m ne h
          rw [← ball] at b
          obtain ⟨x,hx,e⟩ := b
          exact ⟨x,by simpa [mem_ball] using (show dist x 0 ≤ 1 from le_of_lt hx),e⟩
      obtain ⟨x,hx,rfl⟩ := ex
      have x0 : 0 < ‖x‖ := norm_pos_iff.mpr (fun e => n (congrArg f e))
      let z : Circle := ⟨‖x‖⁻¹ • x,by
        change _ ∈ sphere (0:ℂ) 1
        rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr x0.le)]
        exact inv_mul_cancel₀ x0.ne'⟩
      let t : I := ⟨1-‖x‖,by constructor <;> linarith⟩
      refine ⟨(z,t),fun e => ?_,?_⟩
      · have a : 1-‖x‖ = 1 := congrArg Subtype.val e
        linarith
      · change f ((1-(1-‖x‖)) • (‖x‖⁻¹ • x)) = _
        rw [sub_sub_cancel,smul_inv_smul₀ x0.ne']
  · rw [← bd]
    ext y
    have eq (z : Circle) : k (z,0) = f z.val := by simp [k,u]
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨_,z.property,(eq z).symm⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,eq _⟩
  · intro a ha b h
    have e : u a = u b := fi h
    have n := congrArg (fun z : ℂ => ‖z‖) e
    rw [norm,norm] at n
    have t : a.2 = b.2 := Subtype.ext (by linarith)
    unfold u at e
    rw [← t] at e
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ (pos a ha).ne' e)) t
end Surface.Epstein
end
#print axioms Surface.Epstein.sleeve_model
