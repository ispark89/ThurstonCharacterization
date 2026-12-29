/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeylTest

@[expose] public section
/-! # Compact support of a pulled-back test function -/
open Set Topology Filter
namespace Surface.Weyl

/-- A test supported inside the image pulls back to a compact subset of
the original patch, even after multiplication by an arbitrary function
and extension by zero. -/
theorem compact_test {D : Set ℂ} {g : ℂ → ℂ} (op : IsOpen D)
    (_cg : ContinuousOn g D) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    {φ : ℂ → ℂ} (cp : HasCompactSupport φ) (sub : tsupport φ ⊆ g '' D)
    (u : ℂ → ℂ) :
    HasCompactSupport (D.indicator (fun z => u z * φ (g z))) ∧
      tsupport (D.indicator (fun z => u z * φ (g z))) ⊆ D := by
  let v := Function.invFunOn g D
  have left : LeftInvOn v g D := inj.leftInvOn_invFunOn
  have cv : ContinuousOn v (g '' D) := by
    rintro _ ⟨x,hx,rfl⟩
    apply ContinuousAt.continuousWithinAt
    refine tendsto_def.mpr fun s hs => ?_
    rw [left hx] at hs
    obtain ⟨t,td,ot,xt⟩ := mem_nhds_iff.mp (inter_mem hs (op.mem_nhds hx))
    have inside := td.trans inter_subset_right
    apply mem_of_superset ((og ot inside).mem_nhds (mem_image_of_mem g xt))
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_preimage, left (inside hz)]
    exact (td hz).1
  have kc : IsCompact (v '' tsupport φ) :=
    (show IsCompact (tsupport φ) from cp).image_of_continuousOn (cv.mono sub)
  have kd : v '' tsupport φ ⊆ D := by
    rintro _ ⟨y,hy,rfl⟩
    exact (Function.invFunOn_pos (sub hy)).1
  have inc : Function.support (D.indicator (fun z => u z * φ (g z))) ⊆ v '' tsupport φ := by
    intro z hz
    have zd := support_indicator_subset hz
    refine ⟨g z, ?_, left zd⟩
    apply subset_closure
    intro eq
    exact hz (by rw [indicator_of_mem zd,show φ (g z) = 0 from eq,mul_zero])
  exact ⟨HasCompactSupport.of_support_subset_isCompact kc inc, (closure_minimal inc kc.isClosed).trans kd⟩

end Surface.Weyl
