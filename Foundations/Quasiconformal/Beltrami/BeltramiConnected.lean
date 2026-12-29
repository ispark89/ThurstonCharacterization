/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AECompose
public import Foundations.TeichmullerSpaces.Deformation.SharpAtlas
public import Foundations.Quasiconformal.Rings.InverseRing

@[expose] public section
open Teichmuller.Deformation
/-! # Connectedness from the Beltrami ball

Use the relative coefficient estimate and MRMT to prove continuity in the
Teichmüller metric. The projection is surjective by Teichmüller existence.
No connectedness or marked-sphere coordinate theorem is used. -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami
open Weyl

/-- The normalized relative map has the small distortion dictated by the
difference of the source coefficients. -/
theorem relative_ring (μ ν : Disk) {k : ℝ} (hk : 0 ≤ k) (kl : k < 1)
    (hm : ‖μ.val‖ ≤ k) (hn : ‖ν.val‖ ≤ k)
    (hd : ‖ν.val - μ.val‖ / (1-k^2) < 1) :
    Surface.FiniteType.RingQC ((1 + ‖ν.val - μ.val‖ / (1-k^2)) /
      (1 - ‖ν.val - μ.val‖ / (1-k^2))) ((solution μ).val.symm.trans (solution ν).val) := by
  let g := (solution μ).val.symm.trans (solution ν).val
  let δ := ‖ν.val - μ.val‖ / (1-k^2)
  have dn : 0 ≤ δ := div_nonneg (norm_nonneg _) (by nlinarith)
  have hg (x : Y) (a : (solution μ).val x = x) (b : (solution ν).val x = x) :
      g x = x := by rw [show g x = (solution ν).val ((solution μ).val.symm x) from rfl,(solution μ).val.symm_apply_eq.mpr a.symm,b]
  have a := normalized μ
  have b := normalized ν
  have normg : Normalized g := ⟨hg _ a.1 b.1,hg _ a.2.1 b.2.1,hg _ a.2.2 b.2.2⟩
  have p := (solution μ).property
  have q := (solution ν).property
  have rg := ((Teichmuller.Deformation.solution_ring μ).inverse (Homeomorph.refl Y) positiveId.oriented p.oriented).trans
    (Teichmuller.Deformation.solution_ring ν)
  have qc := SphereQuadratic.RingQC.ofFT rg ((Positive.of_marking p).symm.trans (Positive.of_marking q)).marking
  have un : finitePlane g = univ := by
    apply eq_univ_of_forall
    intro z
    have hh := finite_image normg.2.2 z
    rwa [south_source] at hh
  have ad := finite_admissible g qc
  rw [un] at ad
  have bd : ∀ᵐ z : ℂ, z ∈ (univ : Set ℂ) →
      ‖dbar (fderiv ℝ (affine g) z)‖ ≤ δ * ‖dz (fderiv ℝ (affine g) z)‖ :=
    (relative_bound μ ν hk kl hm hn).mono fun _ h _ => h
  obtain ⟨ω,hw,eq⟩ := (ad.sobolev isOpen_univ).coefficient isOpen_univ dn hd bd
  have sol : Solves ω.val g := by
    refine ⟨⟨_,qc⟩,?_⟩
    filter_upwards [ad.2.1,eq] with z d e
    exact ⟨d trivial,e trivial⟩
  rw [show (solution μ).val.symm.trans (solution ν).val = g from rfl, unique_solution sol normg]
  apply (Teichmuller.Deformation.solution_ring ω).mono
  have wlt := hw.trans_lt hd
  change (1+‖ω.val‖)/(1-‖ω.val‖) ≤ (1+δ)/(1-δ)
  rw [div_le_div_iff₀ (sub_pos.mpr wlt) (sub_pos.mpr hd)]
  nlinarith

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- The disk of Beltrami coefficients projects continuously onto the
metrized marked space; this is independent of the normalized atlas. -/
theorem disk_projection_continuous (fin : P.Finite) (A : SphereMarking S) :
    letI := Surface.FiniteType.metric fin (Or.inl ⟨A.val⟩)
    Continuous (fun μ : Disk => TeichmullerSpace.mk ((deform A μ).property.marked P)) := by
  let := Surface.FiniteType.metric fin (Or.inl ⟨A.val⟩)
  apply continuous_iff_continuousAt.mpr
  intro μ
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  let k : ℝ := (1+‖μ.val‖)/2
  have hμ := mem_ball_zero_iff.mp μ.property
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have kl : k < 1 := by dsimp [k]; linarith
  have hm : ‖μ.val‖ < k := by dsimp [k]; linarith
  have den : 0 < 1-k^2 := by nlinarith
  let δ (ν : Disk) := ‖ν.val-μ.val‖/(1-k^2)
  have cδ : Continuous δ := by
    unfold δ
    exact (continuous_subtypeVal.sub continuous_const).norm.div_const _
  have d0 : δ μ = 0 := by simp [δ]
  have ct : ContinuousAt (fun ν : Disk => (1+δ ν)/(1-δ ν)) μ := by
    exact (continuousAt_const.add cδ.continuousAt).div
      (continuousAt_const.sub cδ.continuousAt) (by simp [d0])
  have et : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr he
  have nb := (continuous_subtypeVal.norm.continuousAt (x:=μ)).eventually (gt_mem_nhds hm)
  have small := cδ.continuousAt.eventually (gt_mem_nhds (show δ μ < 1 by simp [d0]))
  have near := ct.eventually (gt_mem_nhds (show (1+δ μ)/(1-δ μ) < Real.exp ε by simpa [d0] using et))
  filter_upwards [nb,small,near] with ν hν hδ ht
  let B := deform A μ
  let C := deform A ν
  let g := (solution μ).val.symm.trans (solution ν).val
  have eq : B.val.trans g = C.val := by ext x; simp [B,C,g,deform]
  have iso : SurfaceIsotopicRel (B.val.trans g).toContinuousMap C.val.toContinuousMap P := by
    rw [eq]
    exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => C.val.isHomeomorph⟩
  have le := (External.finite_extremal fin (Or.inl ⟨A.val⟩) (B.property.marked P) (C.property.marked P)).1 _
    g (relative_ring μ ν hk kl hm.le hν.le hδ) iso
  change Real.exp (2 * Surface.FiniteType.distance _ _) ≤ _ at le
  rw [← Surface.FiniteType.metric_dist fin (Or.inl ⟨A.val⟩)] at le
  have h := Real.exp_lt_exp.mp (le.trans_lt ht)
  change dist (TeichmullerSpace.mk (C.property.marked P)) (TeichmullerSpace.mk (B.property.marked P)) < ε
  rw [dist_comm]
  linarith

/-- Teichmüller existence and the spherical tensor integration give
surjectivity. The open Beltrami ball is convex, hence connected. -/
theorem sphere_connected (fin : P.Finite) (A : SphereMarking S) :
    letI := Surface.FiniteType.metric fin (Or.inl ⟨A.val⟩)
    ConnectedSpace (TeichmullerSpace S P) := by
  let := Surface.FiniteType.metric fin (Or.inl ⟨A.val⟩)
  let f (μ : Disk) := TeichmullerSpace.mk ((deform A μ).property.marked P)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨μ,hμ⟩ := Quasiconformal.Tensor.projection_surjective (Quasiconformal.Tensor.sphereIntegration A) fin (Or.inl ⟨A.val⟩) x
    exact ⟨Quasiconformal.Tensor.affineDisk μ,hμ⟩
  have hc : IsConnected (Metric.ball (0 : Coeff) 1) :=
    (convex_ball (0 : Coeff) 1).isConnected ⟨0,Metric.mem_ball_self one_pos⟩
  let : ConnectedSpace Disk := isConnected_iff_connectedSpace.mp hc
  exact onto.connectedSpace (disk_projection_continuous fin A)

end Surface.Beltrami
end
