/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.StripFactor
public import Foundations.Quasiconformal.Principal.StraightenStrip
public import Foundations.Quasiconformal.Principal.StripCoefficient
public import Foundations.Quasiconformal.Principal.StripParameter
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Surface Surface.FiniteType Thurston Thurston.Sphere RiemannSurface.Cylinders
open scoped Manifold Thurston.Sphere OnePoint

/-- The poles are isolated by the deck relation. Sphere continuity gives
removability there. -/
theorem strip_removal {H L : ℝ} {u : ℂ → Y} {g : ℂ ≃ₜ ℂ}
    (du : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip H))
    (emb : ∀ z ∈ strip H, ∀ w ∈ strip H, u z = u w ↔ ∃ n : ℤ, z = w + n)
    (b : BijOn g (strip H) (strip L)) (v : Y ≃ₜ Y)
    (reg : ∀ x ∈ strip H, u x ≠ ∞ →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v ∘ u ∘ g.symm) (g x)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v ∘ u ∘ g.symm) (strip L) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := b.surjOn hy
  apply MDifferentiableAt.mdifferentiableWithinAt
  by_cases h : u x = ∞
  · obtain ⟨D,op,xd,sub,inj⟩ := Quasiconformal.Tensor.deck_local emb hx
    apply removable_at
    · exact v.continuous.continuousAt.comp (f := u ∘ g.symm)
        ((du.continuousOn.continuousAt (show strip H ∈ 𝓝 (g.symm (g x)) by
          rw [g.symm_apply_apply]; exact mem_of_superset (op.mem_nhds xd) sub)).comp
          g.symm.continuous.continuousAt)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((g.isOpenMap D op).mem_nhds (mem_image_of_mem g xd))] with y ne mem
    obtain ⟨z,hz,rfl⟩ := mem
    exact reg z (sub hz) (fun e => ne (congrArg g (inj hz xd (e.trans h.symm))))
  · exact reg x hx h

/-- Image cylinder with the same sharp constant as the analytic equation. -/
theorem NormalPlane.ring_upper {μ : Coeff} {f : ℂ ≃ₜ ℂ} (small : ‖μ‖ < 1)
    (a : NormalPlane μ f) :
    SphereQuadratic.RingQC ((1+‖μ‖)/(1-‖μ‖)) f.onePointCongr := by
  have kp : 1 ≤ (1+‖μ‖)/(1-‖μ‖) := by
    rw [le_div_iff₀ (sub_pos.mpr small)]
    linarith [norm_nonneg μ]
  apply SphereQuadratic.RingQC.ofFT _ (a.marking small)
  refine ⟨kp,fun A => ?_⟩
  obtain ⟨u,du,im,emb⟩ := unit_param A
  obtain ⟨p,me,per,win⟩ := finite_parameter du emb
  obtain ⟨m,mm,bd,pm,eq⟩ := strip_coefficient a me per
  have hp : 0 < A.modulus := div_pos A.hpos A.cpos
  obtain ⟨L,g,lp,b,st,ag,eg,lo,hi⟩ :=
    straighten_strip hp (norm_nonneg μ) small mm bd (fun z _ => pm z)
  have hol := strip_removal du emb b f.onePointCongr
    (fun x hx ne => factor_window small a bd eq ag eg (win x hx ne))
  have inv : InvOn g.symm g (strip A.modulus) (strip L) :=
    ⟨fun z _ => g.symm_apply_apply z,fun z _ => g.apply_symm_apply z⟩
  have bg := b.symm inv.symm
  have step (z : ℂ) (_ : z ∈ strip L) : g.symm (z+1) = g.symm z + 1 := by
    apply g.injective
    rw [g.apply_symm_apply,st,g.apply_symm_apply]
  let B : Cylinder (∅ : Set Y) := ⟨L,1,lp,one_pos,f.onePointCongr ∘ u ∘ g.symm,
    hol,fun _ _ => notMem_empty _,deck_relation emb f.onePointCongr bg step⟩
  refine ⟨B,?_,?_,?_⟩
  · change (f.onePointCongr ∘ u ∘ g.symm) '' strip L = _
    rw [image_comp,image_comp,bg.image_eq,im]
  · rw [show B.modulus = L from div_one _,div_le_iff₀' (zero_lt_one.trans_le kp)]
    exact lo
  · rwa [show B.modulus = L from div_one _]

end Quasiconformal.AhlforsBers
end
