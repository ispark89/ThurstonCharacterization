/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.PlanarReturnDisk

@[expose] public section
open Surface.Curves
/-! # Excursions of proper embedded lines through bounded open regions -/
open Set Function Topology
noncomputable section
namespace Surface.Covering

/-- A proper line entering an open set with compact closure has a
complete excursion: the endpoints lie on its frontier and the open
interval between them lies inside. No regularity of the boundary is needed. -/
theorem proper_line_excursion {T : Type} [TopologicalSpace T] {w : ℝ → T}
    (hw : IsClosedEmbedding w) {U : Set T} (uo : IsOpen U) (uc : IsCompact (closure U))
    {t : ℝ} (ht : w t ∈ U) :
    ∃ a b, a < t ∧ t < b ∧ w a ∈ frontier U ∧ w b ∈ frontier U ∧
      ∀ s ∈ Ioo a b, w s ∈ U := by
  have comp := hw.isProperMap.isCompact_preimage uc
  obtain ⟨l,hl⟩ := comp.bddBelow
  obtain ⟨r,hr⟩ := comp.bddAbove
  have ht' : t ∈ w ⁻¹' closure U := subset_closure ht
  let L := l-1
  let R := r+1
  have lt : L < t := by dsimp [L]; linarith [hl ht']
  have tr : t < R := by dsimp [R]; linarith [hr ht']
  have left : w L ∉ U := fun h => by
    have h' := hl (show L ∈ w ⁻¹' closure U from subset_closure h)
    dsimp [L] at h'; linarith
  have right : w R ∉ U := fun h => by
    have h' := hr (show R ∈ w ⁻¹' closure U from subset_closure h)
    dsimp [R] at h'; linarith
  have cl := uo.isClosed_compl.preimage hw.continuous
  obtain ⟨a,⟨ha,au⟩,mx⟩ := (isCompact_Icc.inter_right cl).exists_isMaxOn
    (show (Icc L t ∩ w ⁻¹' Uᶜ).Nonempty from ⟨L,⟨le_rfl,lt.le⟩,left⟩) continuousOn_id
  obtain ⟨b,⟨hb,bu⟩,mn⟩ := (isCompact_Icc.inter_right cl).exists_isMinOn
    (show (Icc t R ∩ w ⁻¹' Uᶜ).Nonempty from ⟨R,⟨tr.le,le_rfl⟩,right⟩) continuousOn_id
  have at' : a < t := ha.2.lt_of_ne (fun e => au (e.symm ▸ ht))
  have tb : t < b := hb.1.lt_of_ne (fun e => bu (e ▸ ht))
  have gap (s : ℝ) (hs : s ∈ Ioo a b) : w s ∈ U := by
    by_contra bad
    rcases le_total s t with h|h
    · exact hs.1.not_ge (mx (show s ∈ Icc L t ∩ w ⁻¹' Uᶜ from ⟨⟨ha.1.trans hs.1.le,h⟩,bad⟩))
    · exact hs.2.not_ge (mn (show s ∈ Icc t R ∩ w ⁻¹' Uᶜ from ⟨⟨h,hs.2.le.trans hb.2⟩,bad⟩))
  have closed (s : ℝ) (hs : s ∈ Icc a b) : w s ∈ closure U := by
    have e := closure_Ioo (at'.trans tb).ne
    have hh := image_closure_subset_closure_image hw.continuous (mem_image_of_mem w (show s ∈ closure (Ioo a b) from e.symm ▸ hs))
    exact closure_mono (show w '' Ioo a b ⊆ U by rintro _ ⟨s,hs,rfl⟩; exact gap s hs) hh
  refine ⟨a,b,at',tb,⟨closed a ⟨le_rfl,(at'.trans tb).le⟩,?_⟩,⟨closed b ⟨(at'.trans tb).le,le_rfl⟩,?_⟩,gap⟩
  · exact fun h => au (interior_subset h)
  · exact fun h => bu (interior_subset h)

end Surface.Covering
end
