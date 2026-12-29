/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatCoordinate
public import Foundations.TeichmullerSpaces.Hubbard.RowIntegral

@[expose] public section
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex Function
open Surface.Weyl RiemannSurface.Flat Quasiconformal.Rings
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g h : X ≃ₜ Z} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}

/-- A fixed closed horizontal interval in the domain admits an open tube,
so the row identity can be applied using just rational transverse bounds. -/
theorem row_interval {U : Set ℂ} {φ : ℂ → ℂ} {a b : ℝ}
    (op : IsOpen U) (ad : Admissible U φ) (ab : a < b) :
    ∀ᵐ y : ℝ, (∀ t ∈ Icc a b, xy t y ∈ U) →
      (∫ t in Ioo a b, fderiv ℝ φ (xy t y) 1) = φ (xy b y) - φ (xy a y) := by
  let E := fun p : ℝ × ℝ => xy p.1 p.2
  have ce : Continuous E := by unfold E xy; fun_prop
  have test (c d : ℚ) :
      ∀ᵐ y : ℝ, y ∈ Ioo (c:ℝ) (d:ℝ) →
        (∀ t ∈ Icc a b, ∀ s ∈ Icc (c:ℝ) (d:ℝ), xy t s ∈ U) →
        (∫ t in Ioo a b, fderiv ℝ φ (xy t y) 1) = φ (xy b y) - φ (xy a y) := by
    by_cases sub : ∀ t ∈ Icc a b, ∀ s ∈ Icc (c:ℝ) (d:ℝ), xy t s ∈ U
    · by_cases lt : (c:ℝ) < d
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (row_integral op ad ab lt sub)]
          with y h hy _
        exact h hy
      exact Eventually.of_forall fun _ hy _ => (lt (hy.1.trans hy.2)).elim
    exact Eventually.of_forall fun _ _ h => (sub h).elim
  filter_upwards [ae_all_iff.mpr (fun c => ae_all_iff.mpr (test c))] with y h seg
  obtain ⟨V,W,_,wo,hv,hw,sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (op.preimage ce) (show Icc a b ×ˢ ({y} : Set ℝ) ⊆ E ⁻¹' U from by
      rintro ⟨t,s⟩ ⟨ht,hs⟩
      change s = y at hs
      subst s; exact seg t ht)
  obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp wo y (hw (mem_singleton _))
  obtain ⟨c,cl,cy⟩ := exists_rat_btwn (sub_lt_self y rp)
  obtain ⟨d,yd,dh⟩ := exists_rat_btwn (lt_add_of_pos_right y rp)
  refine h c d ⟨cy,yd⟩ ?_
  intro t ht s hs
  apply sub (a := (t,s))
  exact ⟨hv ht,ball (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]
                        constructor <;> linarith [hs.1,hs.2])⟩

theorem ae_xy {P : ℂ → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, P (xy x y) := by
  have m := volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  rw [Measure.volume_eq_prod] at m
  have e := (m.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod e] with y h
  filter_upwards [h] with x hx
  exact (xy_coords (x,y)) ▸ (show P (measurableEquivRealProd.symm (x,y)) from hx)

variable [SecondCountableTopology Z] [CompactSpace X] [CompactSpace Z]
  {C : StretchAtlas (opposite q) h pos} {H : X → ℝ}

theorem HorizontalSpeed.rational_rows (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (op : IsOpen D) (nf : NaturalDevelopment (opposite q) D f) (inj : InjOn f D) :
    ∀ᵐ y : ℝ, ∀ (i : ℕ) (r s : ℚ), r < s →
      (∀ t ∈ Icc (r:ℝ) (s:ℝ), xy t y ∈ D ∩ (g ∘ f) ⁻¹' (C.g i '' C.E i)) →
      ‖C.pull i g f (xy (s:ℝ) y) - C.pull i g f (xy (r:ℝ) y)‖ ≤
        ∫ t in Ioo (r:ℝ) (s:ℝ), H (f (xy t y)) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ?_
  by_cases lt : r < s
  · have ad := C.pull_admissible i qc op nf inj
    have rows := row_interval (C.open_pull i g op nf) ad (show (r:ℝ) < s by exact_mod_cast lt)
    filter_upwards [rows,ae_xy (speed.ae_pull b bs orient qc op nf i)] with y eq v _ seg
    rw [← eq seg]
    apply (norm_integral_le_integral_norm _).trans
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae v,ae_restrict_mem measurableSet_Ioo] with t vt ht
    exact vt (seg t (Ioo_subset_Icc_self ht))
  exact Eventually.of_forall fun _ h => (lt h).elim
end Teichmuller.Hubbard
