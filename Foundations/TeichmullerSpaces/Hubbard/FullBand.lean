/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MaximalBand
public import Foundations.TeichmullerSpaces.Hubbard.LocalBands

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {Y : Set X}

omit [T2Space X] in
theorem band_image_open {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nf : NaturalDevelopment q D f) :
    IsOpen (f '' D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [← nf.map_nhds op hz,Filter.mem_map]
  exact mem_of_superset (op.mem_nhds hz) (subset_preimage_image _ _)

/-- Every point has an open strip chart. If it meets the maximal
development its whole image is already in the development. -/
theorem full_band (yo : IsOpen Y) (conn : IsConnected Y) (sat : HorizontalSaturated q Y)
    (per : PeriodicRegion q Y) :
    ∃ (H : Set ℝ) (f : ℂ → X), IsOpen H ∧ Convex ℝ H ∧ 0 ∈ H ∧
      NaturalDevelopment q (im ⁻¹' H) f ∧ f '' (im ⁻¹' H) = Y ∧
      ∃ T : ℝ, 0 < T ∧ f 0 = f (T:ℂ) := by
  obtain ⟨x,hx⟩ := conn.nonempty
  obtain ⟨d,g,dp,ng,gx,gy⟩ := local_band yo sat per hx
  let seed : BandExtension q Y g :=
    ⟨Ioo (-d) d,isOpen_Ioo,convex_Ioo _ _,⟨neg_lt_zero.mpr dp,dp⟩,g,ng,gy,.rfl⟩
  obtain ⟨M,mx⟩ := seed.maximal
  let V := M.f '' M.domain
  have vo : IsOpen V := band_image_open M.opened M.nat
  have vy : V ⊆ Y := image_subset_iff.mpr M.into
  have lim (y : X) (hy : y ∈ Y) (cl : y ∈ closure V) : y ∈ V := by
    obtain ⟨b,k,bp,nk,ky,into⟩ := local_band yo sat per hy
    have m : y ∈ k '' (im ⁻¹' Ioo (-b) b) := ⟨0,⟨neg_lt_zero.mpr bp,bp⟩,ky⟩
    obtain ⟨_,⟨v,hv,rfl⟩,u,hu,eq⟩ := mem_closure_iff_nhds.mp cl _
      ((band_image_open (isOpen_Ioo.preimage continuous_im) nk).mem_nhds m)
    exact M.absorb mx isOpen_Ioo (convex_Ioo _ _) nk into hu hv eq m
  have vx : x ∈ V := ⟨0,M.center,M.germ.eq_of_nhds.trans gx⟩
  have sub : Y ⊆ V ∪ (closure V)ᶜ :=
    fun y hy => or_iff_not_imp_left.mpr fun hm cl => hm (lim y hy cl)
  have yv := (conn.isPreconnected.subset_or_subset vo isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ m n => n (subset_closure m)) sub).resolve_right
      (fun h => h hx (subset_closure vx))
  refine ⟨_,M.f,M.op,M.cv,M.zero,M.nat,subset_antisymm vy yv,?_⟩
  obtain ⟨T,tp,all⟩ := per
  have e := period_hit tp M.opened M.nat (u := 0)
    (fun t _ => show ((0:ℂ)+t).im ∈ M.heights by simpa using M.zero) (all _ (M.into M.center)).2.1
  exact ⟨T,tp,by simpa using e.symm⟩
end Teichmuller.Hubbard
