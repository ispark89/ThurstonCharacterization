/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatDisk
public import Foundations.TeichmullerSpaces.Hubbard.IsotopyTracks
public import Foundations.TeichmullerSpaces.Hubbard.DiskControl
public import Foundations.TeichmullerSpaces.Hubbard.FlatIsometry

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
  {J : Set X} {W : Type} [MetricSpace W]

/-- Homotopies stay in the punctured surface. Only lengths are evaluated
in its metric compactification. In particular a homotopy cannot cross a pole. -/
def MinimizingRows (q : QuadraticDifferential P) (E : C(↥(Pᶜ),W)) : Prop :=
  ∀ (J : Set X) (R : ReturnBox q J), InjOn R.f (flowBox R.T R.H) →
    ∀ y, ∀ hy : y ∈ R.base,
      ∀ A : C(unitInterval × unitInterval, ↥(Pᶜ)),
        (∀ s, A (0,s) = R.row y hy s) →
        (if R.cylinder then ∀ t, A (t,0) = A (t,1)
        else ∀ t, A (t,0) = R.row y hy 0 ∧ A (t,1) = R.row y hy 1) →
        ENNReal.ofReal R.T ≤ eVariationOn (fun s => E (A (1,s))) univ

structure TrackedComparison (D : FlatModel q K) (h g : X ≃ₜ Z) where
  G : C(↥(Pᶜ), ↥(Pᶜ))
  H : (ContinuousMap.id _).Homotopy G
  rep : ∀ x, (G x).val = h.symm (g x.val)
  δ : ℝ
  nonneg : 0 ≤ δ
  move : ∀ x, ∃ r : Path x (G x), (H.evalAt x).Homotopic r ∧
    (r.map D.restrict.continuous).length ≤ ENNReal.ofReal δ

theorem close_tracks {Y : Type} [TopologicalSpace Y] (E : C(Y,W))
    {G : C(Y,Y)} (H : (ContinuousMap.id _).Homotopy G)
    {a b : Y} (p : Path a b) {δ d : ℝ} (hd : 0 ≤ δ)
    (move : ∀ x, ∃ r : Path x (G x), (H.evalAt x).Homotopic r ∧
      (r.map E.continuous).length ≤ ENNReal.ofReal δ)
    (nd : 0 ≤ d) (image : (p.map (E.comp G).continuous).length ≤ ENNReal.ofReal d) :
    ∃ r : Path a b, p.Homotopic r ∧
      (r.map E.continuous).length ≤ ENNReal.ofReal (δ+d+δ) := by
  obtain ⟨u,hu,mu⟩ := move a
  obtain ⟨v,hv,mv⟩ := move b
  have sq := Path.Homotopic.map_trans_evalAt H p
  have edge := sq.hcomp (Path.Homotopic.refl (H.evalAt b).symm)
  have cancel := (Path.Homotopic.refl (p.map (ContinuousMap.id _).continuous)).hcomp
    (Path.Homotopic.trans_symm (H.evalAt b))
  have rel := (Path.Homotopic.trans_refl _).symm.trans
    (cancel.symm.trans ((Path.Homotopic.trans_assoc _ _ _).symm.trans edge))
  refine ⟨(u.trans (p.map G.continuous)).trans v.symm,?_,?_⟩
  · exact rel.trans ((hu.hcomp (Path.Homotopic.refl _)).hcomp hv.symm₂)
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,Path.length_trans,Path.length_trans,
    Path.length_symm,ENNReal.ofReal_add (add_nonneg hd nd) hd,ENNReal.ofReal_add hd nd]
  exact add_le_add (add_le_add mu image) mv

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem TrackedComparison.lower {D : FlatModel q K} (A : TrackedComparison D h g)
    (short : MinimizingRows q D.restrict) (R : ReturnBox q J)
    (inj : InjOn R.f (flowBox R.T R.H)) (y : ℝ) (hy : y ∈ R.base)
    {d : ℝ} (nd : 0 ≤ d)
    (image : ((R.rowPath y hy).map (D.restrict.comp A.G).continuous).length ≤ ENNReal.ofReal d) :
    (if R.cylinder then R.T else R.T - 2*A.δ) ≤ d := by
  let p := R.rowPath y hy
  have minRow := short J R inj y hy
  cases hc : R.cylinder with
  | false =>
    obtain ⟨r,⟨F⟩,le⟩ := close_tracks D.restrict A.H p A.nonneg A.move nd image
    have lo := minRow F.toHomotopy.toContinuousMap (fun s => F.apply_zero s) (by
      rw [hc]
      exact fun t => ⟨F.source t,F.target t⟩)
    have len : ENNReal.ofReal R.T ≤ (r.map D.restrict.continuous).length := by
      rw [Path.length_eq_eVariationOn]
      convert lo using 2
      ext t
      exact congrArg D.restrict (F.apply_one t).symm
    have ll := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg A.nonneg nd) A.nonneg)).mp
      (len.trans le)
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith
  | true =>
    let F : C(unitInterval × unitInterval,↥(Pᶜ)) :=
      ⟨fun t => A.H (t.1,p t.2),A.H.continuous.comp (continuous_fst.prodMk
        (p.continuous.comp continuous_snd))⟩
    have lo := minRow F (fun s => A.H.apply_zero (p s)) (by
      rw [hc]
      intro t
      change A.H (t,R.row y hy 0) = A.H (t,R.row y hy 1)
      rw [R.row_loop hc y hy])
    have len : ENNReal.ofReal R.T ≤ (p.map (D.restrict.comp A.G).continuous).length := by
      rw [Path.length_eq_eVariationOn]
      convert lo using 2
      ext t
      exact congrArg D.restrict (A.H.apply_one (p t)).symm
    exact (ENNReal.ofReal_le_ofReal_iff nd).mp (len.trans image)

variable [ConnectedSpace X] [SecondCountableTopology Z] [CompactSpace X] [CompactSpace Z]
  [MeasurableSpace X] [BorelSpace X]
  {C : StretchAtlas (opposite q) h pos} {H : X → ℝ}

/-- Hubbard's two length bounds before integration over the transverse
interval. The competitor's speed estimate follows from ring QC. -/
theorem HorizontalSpeed.tracked_bound (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (a : (opposite q).area univ = 1) {D : FlatModel (opposite q) K}
    (M : TrackedComparison D h g) (short : MinimizingRows (opposite q) D.restrict)
    (R : ReturnBox (opposite q) J) (inj : InjOn R.f (flowBox R.T R.H)) :
    (R.toStrip C inj).LineBound H M.δ := by
  change ∀ᵐ y ∂volume.restrict (Ioo 0 R.H),
    IntegrableOn (fun x => H ((R.toStrip C inj).coord (x,y))) (Ioo 0 R.T) →
    (if R.cylinder then R.T else R.T - 2*M.δ) ≤
      ∫ x in Ioo 0 R.T, H ((R.toStrip C inj).coord (x,y))
  have rep : ∀ x, (D.restrict.comp M.G) x = (D.e ∘ h.symm) (g x.val) :=
    fun x => congrArg D.e (M.rep x)
  filter_upwards [speed.row_length b bs orient qc a (D.chart C) rep R inj,
    ae_restrict_mem measurableSet_Ioo] with y upper hy int
  have yb : y ∈ R.base := by rwa [R.interval]
  have eq : (fun x => H ((R.toStrip C inj).coord (x,y))) =ᵐ[volume.restrict (Ioo 0 R.T)]
      (fun x => H (R.f (xy x y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change H (R.placement (measurableEquivRealProd.symm (x,y))) = _
    rw [xy_coords,R.placed (R.domain _ yb _ (Ioo_subset_Icc_self hx))]
  obtain ⟨nonneg,le⟩ := upper yb ((integrable_congr eq).mp int)
  rw [integral_congr_ae eq]
  exact M.lower short R inj y yb nonneg le

end Teichmuller.Hubbard
