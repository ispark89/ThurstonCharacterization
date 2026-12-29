/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SkeletonFaces
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section
open Set Function Metric Topology Surface Thurston
open scoped Pointwise
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- A compact convex planar region, with a prescribed interior center,
is an isotopy cell after injective projection in an open chart. -/
theorem convex_projected_cell {T : ℂ → S} (ct : Continuous T) (ot : IsOpenMap T)
    {B W : Set ℂ} (cp : IsCompact B) (conv : Convex ℝ B)
    (op : IsOpen W) (sub : B ⊆ W) (inj : InjOn T W)
    {c : ℂ} (hc : c ∈ interior B) :
    ∃ D : IsotopyCell S, D.A = T '' B ∧ interior D.A = T '' interior B ∧
      (D.e diskCenter).val = T c := by
  let U := (-c) +ᵥ B
  have uc : Convex ℝ U := conv.vadd _
  have cu : IsCompact U := cp.image (continuous_const.add continuous_id')
  have zn : U ∈ 𝓝 (0:ℂ) := by
    rw [← mem_interior_iff_mem_nhds,show interior U = -c +ᵥ interior B from interior_vadd _ _]
    exact ⟨c,hc,by simp⟩
  have s₀ : (UnitDisk : Set ℂ) ∈ 𝓝 (0:ℂ) := closedBall_mem_nhds _ one_pos
  let g := gaugeRescaleHomeomorph (UnitDisk : Set ℂ) U (convex_closedBall _ _)
    s₀ (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
    uc zn (NormedSpace.isVonNBounded_of_isBounded ℝ cu.isBounded)
  have im : g '' UnitDisk = U := by
    have e := image_gaugeRescaleHomeomorph_closure (convex_closedBall (0:ℂ) 1)
      s₀ (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
      uc zn (NormedSpace.isVonNBounded_of_isBounded ℝ cu.isBounded)
    rw [isClosed_closedBall.closure_eq,cu.isClosed.closure_eq] at e
    exact e
  let h := g.trans (Homeomorph.addLeft c)
  have him : h '' UnitDisk = B := by
    change (fun z => c + g z) '' UnitDisk = B
    rw [← image_image,im]
    change c +ᵥ ((-c) +ᵥ B) = B
    simp
  have hctr : h 0 = c := by
    change c + gaugeRescale (UnitDisk : Set ℂ) U 0 = c
    rw [gaugeRescale_zero,add_zero]
  have hi : h '' interior UnitDisk = interior B := by rw [h.image_interior,him]
  let A := T '' B
  have Acl : IsClosed A := (cp.image ct).isClosed
  have it (z : ℂ) (hz : z ∈ B) : T z ∈ interior A ↔ z ∈ interior B := by
    constructor
    · intro hz'
      have O : IsOpen (W ∩ T ⁻¹' interior A) := op.inter (isOpen_interior.preimage ct)
      have inc : W ∩ T ⁻¹' interior A ⊆ B := by
        rintro w ⟨hw,hw'⟩
        obtain ⟨v,hv,e⟩ := interior_subset hw'
        exact (inj (sub hv) hw e) ▸ hv
      exact interior_mono inc (O.interior_eq.symm ▸ (show z ∈ W ∩ T ⁻¹' interior A from ⟨sub hz,hz'⟩))
    · intro hz'
      exact (isOpenMap_iff_image_interior.mp ot B) (mem_image_of_mem T hz')
  have Aint : interior A = T '' interior B := by
    refine Subset.antisymm ?_ (isOpenMap_iff_image_interior.mp ot B)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := interior_subset hx
    exact ⟨z,(it z hz).mp hx,rfl⟩
  let k : UnitDisk → S := T ∘ h ∘ Subtype.val
  have ck : Continuous k := ct.comp (h.continuous.comp continuous_subtypeVal)
  have hk (z : UnitDisk) : h z.val ∈ B := him ▸ mem_image_of_mem h z.property
  have ik : Injective k := fun z w e => Subtype.ext (h.injective (inj (sub (hk z)) (sub (hk w)) e))
  have kr : range k = A := by
    rw [show k = (T ∘ h) ∘ Subtype.val from rfl,range_comp,Subtype.range_coe,image_comp,him]
  let e : UnitDisk ≃ₜ A := (ck.isClosedEmbedding ik).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr kr)
  have in' (z : UnitDisk) : (e z).val ∈ interior A ↔ ‖z.val‖ < 1 := by
    change T (h z.val) ∈ interior A ↔ _
    rw [it _ (hk z),← hi]
    have eq : h z.val ∈ h '' interior UnitDisk ↔ z.val ∈ interior UnitDisk := by
      constructor
      · rintro ⟨w,hw,he⟩
        exact h.injective he ▸ hw
      · exact mem_image_of_mem h
    rw [eq,interior_closedBall _ one_ne_zero,mem_ball_zero_iff]
  refine ⟨⟨A,e,?_⟩,rfl,Aint,?_⟩
  · intro z
    rw [frontier,Acl.closure_eq,mem_sdiff,in']
    have b := mem_closedBall_zero_iff.mp z.property
    exact ⟨fun q => le_antisymm b (le_of_not_gt q.2),fun eq => ⟨(e z).property,eq.not_lt⟩⟩
  · change T (h 0) = T c
    rw [hctr]

end Surface.Disk
end
