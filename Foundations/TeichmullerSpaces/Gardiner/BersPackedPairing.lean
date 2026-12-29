/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersQuadratic

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor Surface.Beltrami
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

theorem measurable_lifted_piece (fin : P.Finite) (e : Coordinate M.X) {T : Set ℂ}
    (mt : MeasurableSet T) (st : T ⊆ H.regularTarget e) :
    MeasurableSet (Collar.halfPlane ∩ H.projection ⁻¹' (e.val.symm '' T)) := by
  obtain ⟨E,U,I,cnt,B,data,cov,_,comm,onto⟩ := H.coordinate_partition fin e
  let A (i : ℕ) := E i ∩ T
  have sa (i : ℕ) : A i ⊆ U i := inter_subset_left.trans (data i).2.2
  have ma (i : ℕ) : MeasurableSet (A i) := (data i).2.1.inter mt
  have acov : (⋃ i, A i) = T := by simp only [A,← iUnion_inter,cov,inter_eq_right.mpr st]
  have ve (i : ℕ) : (B i).lifted (A i) = Collar.halfPlane ∩ H.projection ⁻¹' (e.val.symm '' A i) :=
    H.coordinate_lifted_eq e (B i) (comm i) (onto i) (sa i)
  have vm (i : ℕ) : MeasurableSet ((B i).lifted (A i)) := by
    let := cnt i
    exact MeasurableSet.iUnion fun j => (B i).image_measurable (ma i) (sa i) j
  have eq : (⋃ i, (B i).lifted (A i)) = Collar.halfPlane ∩ H.projection ⁻¹' (e.val.symm '' T) := by
    simp_rw [ve]
    rw [← inter_iUnion,← preimage_iUnion,← image_iUnion,acov]
  rw [← eq]
  exact MeasurableSet.iUnion vm

/-- The integral of the descended differential against a Beltrami tensor
is the integral against its lift on the whole upper half-plane. This
version uses exactly the preferred packing in the Gardiner proof. -/
theorem pushQuadratic_pairing (fin : P.Finite) (A : PreferredPacking M.X) (cov : A.Covers)
    (k : ℂ → ℂ) (kh : DifferentiableOn ℂ k Collar.halfPlane) (ik : IntegrableOn k Collar.halfPlane)
    (η : tensors M.X) :
    A.totalTest η (H.pushQuadratic fin k kh ik) =
      -(∫ z in Collar.halfPlane, H.parameters.lift η z * k z).re := by
  let q := H.pushQuadratic fin k kh ik
  let T (i : Fin A.n) := A.piece i ∩ H.regularTarget (A.coord i)
  let W (i : Fin A.n) := Collar.halfPlane ∩ H.projection ⁻¹' ((A.coord i).val.symm '' T i)
  have mt (i : Fin A.n) : MeasurableSet (T i) :=
    (A.measurable i).inter (H.regularTarget_open fin (A.coord i)).measurableSet
  have mw (i : Fin A.n) : MeasurableSet (W i) := H.measurable_lifted_piece fin _ (mt i) inter_subset_right
  have wd : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j h
    exact (A.disjoint i j h).preimage H.projection |>.mono
      (inter_subset_right.trans (preimage_mono (image_mono inter_subset_left)))
      (inter_subset_right.trans (preimage_mono (image_mono inter_subset_left)))
  have wc : (⋃ i, W i) = Collar.halfPlane := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    obtain ⟨i,h1,h2⟩ := cov (H.projection z)
    refine mem_iUnion.mpr ⟨i,hz, (A.coord i).val (H.projection z), ⟨h2,A.inside i h2,?_⟩,?_⟩
    · change (A.coord i).val.symm ((A.coord i).val (H.projection z)) ∉ M.f '' P
      rw [(A.coord i).val.left_inv h1]
      exact H.projection_regular z
    · exact (A.coord i).val.left_inv h1
  have eq (i : Fin A.n) : A.test η q i = -(∫ z in W i, H.parameters.lift η z * k z).re := by
    let a := localParam (A.center i)
    have pair := (H.trace_chart_integral fin k ik (A.coord i) (mt i) inter_subset_right).2.2 η a
      inter_subset_left (fun _ _ => rfl)
    have ii : IntegrableOn (fun z => η.val a z * H.traceCoeff k (A.coord i) z) (T i) :=
      (H.trace_chart_integral fin k ik (A.coord i) (mt i) inter_subset_right).1.mul_of_top_right
        ((Lp.memLp (η.val a)).restrict _)
    have cut : (∫ z in A.piece i, -(η.val a z * H.traceCoeff k (A.coord i) z).re) =
        ∫ z in T i, -(η.val a z * H.traceCoeff k (A.coord i) z).re := by
      rw [← setIntegral_indicator (H.regularTarget_open fin (A.coord i)).measurableSet]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ H.regularTarget (A.coord i)
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz,H.traceCoeff_zero k _ _ hz,mul_zero,Complex.zero_re,neg_zero]
    change (∫ z in A.piece i, -(η.val a z * H.traceCoeff k (A.coord i) z).re) = _
    have r : (∫ z in T i, (η.val a z * H.traceCoeff k (A.coord i) z).re) =
        (∫ z in T i, η.val a z * H.traceCoeff k (A.coord i) z).re := integral_re ii
    rw [cut,integral_neg,r,pair]
  rw [PreferredPacking.totalTest]
  change (∑ i, A.test η q i) = _
  simp_rw [eq]
  rw [Finset.sum_neg_distrib,← Complex.re_sum]
  have int : IntegrableOn (fun z => H.parameters.lift η z * k z) Collar.halfPlane :=
    ik.mul_of_top_right ((Lp.memLp (H.parameters.lift η)).restrict _)
  have sum := integral_iUnion mw wd (by rwa [wc] : IntegrableOn (fun z => H.parameters.lift η z * k z) (⋃ i, W i))
  rw [wc,tsum_fintype] at sum
  rw [← sum]

/-- The real part of the Bers derivative is the genuine intrinsic
Beltrami pairing with an integrable quadratic differential on the
original compactified surface. -/
theorem bers_pairing_intrinsic (fin : P.Finite) (A : PreferredPacking M.X) (cov : A.Covers)
    (η : tensors M.X) (w : ℂ) (hw : w.im < 0) :
    (fderiv ℂ (fun v : tensors M.X => H.bers v w) 0 η).re =
      (6/Real.pi) * A.totalTest η (H.bersQuadratic fin w hw) := by
  rw [H.bers_pairing_cover η w hw,bersQuadratic,
    H.pushQuadratic_pairing fin A cov (bersKernel w) (bersKernel_hol hw) (bersKernel_integrable hw) η]
  have eq : (∫ z in Collar.halfPlane, H.parameters.lift η z / (z-w)^4) =
      ∫ z in Collar.halfPlane, H.parameters.lift η z * bersKernel w z := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => div_eq_mul_inv _ _
  rw [eq]
  rw [show -(6/(Real.pi:ℂ)) = ((-(6/Real.pi):ℝ):ℂ) by push_cast; rfl]
  simp [Complex.mul_re]

end HyperbolicMotionData
end Teichmuller.Gardiner
end
