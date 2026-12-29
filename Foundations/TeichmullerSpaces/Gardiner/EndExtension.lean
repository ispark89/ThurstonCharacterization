/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.EndControl
@[expose] public section
open Set Filter Topology Metric Surface Function
noncomputable section
namespace Teichmuller.Gardiner
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {P : Set X}
variable [CompactSpace X] {Y : Type} [TopologicalSpace Y] {ι : Type}
  [TopologicalSpace ι] {i₀ : ι} {g : ι → (Y ≃ₜ Y)} {j : Y → X}

theorem extend_family (fin : P.Finite) (emb : IsOpenEmbedding j) (ran : range j = Pᶜ)
    (lim : Tendsto (fun i => (g i).toContinuousMap) (𝓝 i₀) (𝓝 (Homeomorph.refl Y).toContinuousMap)) :
    ∃ G : ι → (X ≃ₜ X), Tendsto (fun i => (G i).toContinuousMap) (𝓝 i₀)
      (𝓝 (Homeomorph.refl X).toContinuousMap) ∧
      ∀ᶠ i in (𝓝 i₀), (∀ x ∈ P, G i x = x) ∧ ∀ y, G i (j y) = j (g i y) := by
  classical
  let F (i : ι) (x : X) := if h : x ∈ range j then j ((g i).symm h.choose) else x
  have off (i : ι) (x : X) (hx : x ∈ P) : F i x = x :=
    dite_eq_right (by rw [ran]; exact not_not.mpr hx)
  have e (i : ι) (y : Y) : F i (j y) = j ((g i).symm y) := by
    have hy := mem_range_self (f := j) y
    unfold F
    rw [dite_eq_left hy,emb.injective hy.choose_spec]
  have nj (y : Y) : j y ∉ P := by rw [← mem_compl_iff,← ran]; exact mem_range_self y
  have casesX (x : X) : x ∈ P ∨ ∃ y, j y = x := by
    by_cases h : x ∈ P
    · exact .inl h
    exact .inr (show x ∈ range j by rw [ran]; exact h)
  have bij (i : ι) : Bijective (F i) := by
    constructor
    · intro x y h
      rcases casesX x with a | ⟨v,rfl⟩ <;> rcases casesX y with b | ⟨w,rfl⟩
      · rwa [off i x a,off i y b] at h
      · rw [off i x a,e] at h
        exact (nj _ (h ▸ a)).elim
      · rw [off i y b,e] at h
        exact (nj _ (h.symm ▸ b)).elim
      · rw [e,e] at h
        exact congrArg j ((g i).symm.injective (emb.injective h))
    · intro x
      rcases casesX x with a | ⟨y,rfl⟩
      · exact ⟨x,off i x a⟩
      exact ⟨j (g i y),by rw [e,Homeomorph.symm_apply_apply]⟩
  have cont (x : X) (hx : x ∈ P) : ∀ᶠ i in (𝓝 i₀), ContinuousAt (F i) x := by
    obtain ⟨W,o,m,s,_⟩ := exists_open_between_and_isCompact_closure (isCompact_singleton (x := x))
      (fin.sdiff (t := {x})).isClosed.isOpen_compl (by simp)
    obtain ⟨V,vo,vx,vw,t⟩ := inverse_trap fin emb ran lim (o.mem_nhds (singleton_subset_iff.mp m))
    filter_upwards [t] with i ti
    have one (z : X) (hz : z ∈ closure W) (p : z ∈ P) : z = x := by
      by_contra n
      exact s hz ⟨p,n⟩
    rw [ContinuousAt,off i x hx]
    apply tendsto_def.mpr
    intro A ha
    obtain ⟨B,ba,bo,bx⟩ := mem_nhds_iff.mp ha
    let K := closure W \ B
    have k : K ⊆ range j := by
      rw [ran]
      intro z hz hp
      exact hz.2 ((one z hz.1 hp).symm ▸ bx)
    have cp : IsCompact (j ⁻¹' K) := by
      rw [emb.isInducing.isCompact_iff,image_preimage_eq_of_subset k]
      exact (isClosed_closure.sdiff bo).isCompact
    have cc := (cp.image (g i).continuous).image emb.continuous
    have miss : x ∉ j '' ((g i) '' (j ⁻¹' K)) := by
      rintro ⟨y,_,rfl⟩
      exact nj y hx
    filter_upwards [vo.mem_nhds vx,cc.isClosed.isOpen_compl.mem_nhds miss] with z hz dis
    change F i z ∈ A
    apply ba
    rcases casesX z with p | ⟨y,rfl⟩
    · rw [off i z p,one z (subset_closure (vw hz)) p]
      exact bx
    rw [e]
    by_contra no
    exact dis ⟨y,⟨(g i).symm y,⟨subset_closure (ti y hz),no⟩,(g i).apply_symm_apply y⟩,rfl⟩
  have all : ∀ᶠ i in (𝓝 i₀), Continuous (F i) := by
    filter_upwards [(eventually_all_finite fin).mpr cont] with i c
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases casesX x with p | ⟨y,rfl⟩
    · exact c x p
    apply emb.continuousAt_iff.mp
    rw [show F i ∘ j = j ∘ (g i).symm from funext (e i)]
    exact (emb.continuous.comp (g i).symm.continuous).continuousAt
  let G (i : ι) : X ≃ₜ X := if h : Continuous (F i) then
    (show Continuous (Equiv.ofBijective (F i) (bij i)) from h).homeoOfEquivCompactToT2.symm
    else Homeomorph.refl X
  have inv (i : ι) (h : Continuous (F i)) (x : X) : G i (F i x) = x := by
    unfold G
    rw [dite_eq_left h]
    exact (Equiv.ofBijective (F i) (bij i)).symm_apply_apply _
  refine ⟨G,?_,?_⟩
  · apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K cp U op maps
    have ev : ∀ᶠ i in (𝓝 i₀), ∀ x ∈ Uᶜ, F i x ∈ Kᶜ := by
      apply op.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
      intro x hx
      have nx : x ∉ K := fun k => hx (maps k)
      obtain ⟨V,vo,vx,vs,t⟩ := inverse_trap fin emb ran lim (cp.isClosed.isOpen_compl.mem_nhds nx)
      filter_upwards [continuous_fst.continuousAt.eventually t,continuous_snd.continuousAt.eventually (vo.eventually_mem vx)]
        with a ta va
      rcases casesX a.2 with p | ⟨y,hy⟩
      · rw [off _ _ p]
        exact vs va
      · rw [← hy,e]
        exact ta y (hy.symm ▸ va)
    filter_upwards [all,ev] with i ci ei
    intro x hx
    change G i x ∈ U
    obtain ⟨y,rfl⟩ := (bij i).2 x
    rw [inv i ci]
    exact by_contra fun n => ei y n hx
  · filter_upwards [all] with i ci
    constructor
    · intro x hx
      simpa only [off i x hx] using inv i ci x
    · intro y
      simpa only [e,Homeomorph.symm_apply_apply] using inv i ci (j (g i y))

end Teichmuller.Gardiner
end
