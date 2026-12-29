/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DiskCoverEquicontinuity
public import Foundations.RiemannSurfaces.Cylinders.RegularLocus
public import TeichmullerSpace.Automorphism

@[expose] public section
open Thurston Surface Surface.FiniteType Quasiconformal.Rings Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff Uniformity Thurston.Sphere OnePoint ENNReal
noncomputable section
namespace Quasiconformal.Rings

/-- Uniform area, rather than a bounded range, is all that the
logarithmic annulus estimate requires. -/
theorem ring_modulus_of_area {D : Set ℂ} {K A : ℝ} (one : 1 ≤ K)
    (an : 0 ≤ A) (op : IsOpen D) {x : ℂ} (hx : x ∈ D) {ε : ℝ} (ep : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ D ∧
      0 < δ ∧ Metric.ball x δ ⊆ D ∧
      ∀ f : ℂ → ℂ, RingOn K D f → ContinuousOn f D → InjOn f D →
        volume.real (f '' Metric.ball x R) ≤ A →
        ∀ y ∈ Metric.ball x δ, dist (f y) (f x) < ε := by
  obtain ⟨R,Rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let L := A / (ε/4)^2 + 1
  have sq : 0 < (ε/4)^2 := by positivity
  have lp : 0 < L := by dsimp [L]; positivity
  have kp : 0 < K := zero_lt_one.trans_le one
  let t := 2*Real.pi*K*L
  have tp : 0 < t := by dsimp [t]; positivity
  let δ := R / Real.exp t
  have dp : 0 < δ := div_pos Rp (Real.exp_pos _)
  have dr : δ < R := by
    apply (div_lt_iff₀ (Real.exp_pos t)).mpr
    have h : 1 < Real.exp t := Real.one_lt_exp_iff.mpr tp
    nlinarith [mul_pos Rp (sub_pos.mpr h)]
  have ratio : Real.log (R/δ)/(2*Real.pi)/K = L := by
    have e : R/δ = Real.exp t := by dsimp [δ]; field_simp
    rw [e,Real.log_exp]
    dsimp [t]
    field_simp
  refine ⟨R,δ,Rp,sub,dp,(Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall dr.le)).trans sub,?_⟩
  intro f q c i area y hy
  have h := q.log_oscillation op c i dp dr sub (Metric.mem_ball.mp hy).le
  rw [ratio] at h
  by_contra! le
  have low : (ε/4)^2 ≤ (dist (f y) (f x)/4)^2 := by
    apply pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e : (ε/4)^2 * L = A + (ε/4)^2 := by dsimp [L]; field_simp
  have contra := (mul_le_mul_of_nonneg_right low lp.le).trans (h.trans area)
  rw [e] at contra
  linarith

section Plane
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Z]

omit [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) ω Z] in
/-- In a compact plane quotient with translation deck group, all compact
sets on which the projection is injective have a common area bound.
Take a bounded set of representatives, use finitely many translates to
cover the compact set, and translate the pieces back. Distinct pieces
are disjoint after translating since the projection is injective. -/
theorem plane_cover_area_bound [CompactSpace Z] {T : ℂ → Z}
    (cov : IsCoveringMap T) (surj : Surjective T)
    (deck : ∀ u v : ℂ, T u = T v → ∀ z, T (z+(v-u)) = T z) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ E : Set ℂ, IsCompact E → InjOn T E →
      volume.real E ≤ A := by
  classical
  obtain ⟨L,cp,onto⟩ := compact_lifts_of_open_surj cov.isOpenMap surj
  obtain ⟨R,bR⟩ := cp.isBounded.subset_ball (c := (0:ℂ))
  let A := Metric.ball (0:ℂ) R
  refine ⟨volume.real A,ENNReal.toReal_nonneg,?_⟩
  intro E cE inj
  let Δ := {d : ℂ // ∀ z, T (z+d) = T z}
  let V (d : Δ) := (fun z => z+d.val) '' A
  have op (d : Δ) : IsOpen (V d) := (Homeomorph.addRight d.val).isOpenMap A Metric.isOpen_ball
  have cover : E ⊆ ⋃ d, V d := by
    intro z hz
    obtain ⟨w,hw,eq⟩ := onto (T z)
    let d : Δ := ⟨z-w,deck w z eq⟩
    exact mem_iUnion.mpr ⟨d,w,bR hw,by change w+(z-w) = z; abel⟩
  obtain ⟨F,hF⟩ := cE.elim_finite_subcover V op cover
  let W (d : Δ) := A ∩ (fun z => z+d.val) ⁻¹' E
  have wmeas (d : Δ) : MeasurableSet (W d) :=
    Metric.isOpen_ball.measurableSet.inter (cE.isClosed.preimage (continuous_id'.add continuous_const)).measurableSet
  have dis : Set.PairwiseDisjoint (↑F : Set Δ) W := by
    intro d _ e _ ne
    apply disjoint_left.mpr
    intro z hd he
    have same := inj hd.2 he.2 ((d.property z).trans (e.property z).symm)
    exact ne (Subtype.ext (add_left_cancel same))
  have piece (d : Δ) : volume (E ∩ V d) = volume (W d) := by
    rw [← measure_preimage_add_right volume d.val (E ∩ V d)]
    congr 1
    ext z
    constructor
    · rintro ⟨he,w,hw,eq⟩
      exact ⟨(add_right_cancel eq) ▸ hw,he⟩
    · rintro ⟨hz,he⟩
      exact ⟨he,z,hz,rfl⟩
  have all : E ⊆ ⋃ d ∈ F, E ∩ V d := by
    intro z hz
    obtain ⟨d,hd⟩ := mem_iUnion.mp (hF hz)
    obtain ⟨hf,hv⟩ := mem_iUnion.mp hd
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hf,hz,hv⟩⟩
  have h : volume E ≤ volume A := calc
    volume E ≤ volume (⋃ d ∈ F, E ∩ V d) := measure_mono all
    _ ≤ ∑ d ∈ F, volume (E ∩ V d) := measure_biUnion_finset_le _ _
    _ = ∑ d ∈ F, volume (W d) := Finset.sum_congr rfl (fun d _ => piece d)
    _ = volume (⋃ d ∈ F, W d) := (measure_biUnion_finset dis (fun d _ => wmeas d)).symm
    _ ≤ volume A := measure_mono (by
      intro z hz
      obtain ⟨d,hd⟩ := mem_iUnion.mp hz
      obtain ⟨_,hm⟩ := mem_iUnion.mp hd
      exact hm.1)
  exact ENNReal.toReal_mono (measure_ball_lt_top (μ := volume)).ne h

/-- All fixed-distortion maps into a compact surface with a holomorphic
plane cover are equicontinuous. The target need not be normalized:
injectivity of the projection on the lifted coordinate disk gives the
uniform area bound. -/
theorem ringQC_equicontinuous_of_plane_cover [CompactSpace Z] {ι X : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {T : ℂ → Z} (cov : IsCoveringMap T) (surj : Surjective T)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) {K : ℝ} (one : 1 ≤ K)
    (g : ι → X ≃ₜ Z) (q : ∀ i, RingQC K (g i)) :
    letI : UniformSpace Z := uniformSpaceOfCompactR1
    Equicontinuous (fun i (x : X) => g i x) := by
  let : UniformSpace Z := uniformSpaceOfCompactR1
  have pc : IsCoveringMap ((univ : Set ℂ).domRestrict T) :=
    cov.comp_homeomorph (Homeomorph.Set.univ ℂ)
  obtain ⟨A,an,bdArea⟩ := plane_cover_area_bound cov surj
    (fun u v e => plane_cover_translation cov hol e)
  obtain ⟨L,cp,onto⟩ := compact_lifts_of_open_surj cov.isOpenMap surj
  let R := Metric.cthickening 1 L
  have cR : IsCompact R := cp.cthickening
  have ucont := cR.uniformContinuousOn_of_continuous cov.continuous.continuousOn
  intro x U hU
  obtain ⟨ε,ep,ctrl⟩ := (Metric.uniformity_basis_dist.uniformContinuousOn_iff
    (𝓤 Z).basis_sets).mp ucont U hU
  let a := chartAt ℂ x
  obtain ⟨r,rp,rinc⟩ := Metric.mem_nhds_iff.mp
    (a.open_target.mem_nhds (a.map_source (mem_chart_source ℂ x)))
  obtain ⟨ρ,δ,ρp,ρsub,δp,sub,bd⟩ := ring_modulus_of_area one an
    (D := Metric.ball (a x) r) Metric.isOpen_ball (Metric.mem_ball_self rp)
    (lt_min zero_lt_one ep)
  filter_upwards [a.open_source.eventually_mem (mem_chart_source ℂ x),
    (a.continuousAt (mem_chart_source ℂ x)).eventually (Metric.ball_mem_nhds (a x) δp)]
    with y ys yd
  intro i
  obtain ⟨w,wl,eq⟩ := onto (g i x)
  obtain ⟨v,rv,cv,iv,mv,center,lf⟩ := open_cover_lift_chart isOpen_univ pc
    hol.mdifferentiableOn (q i) x rp rinc (mem_univ w) eq
  let E := v '' Metric.closedBall (a x) ρ
  have ce : IsCompact E := (isCompact_closedBall _ _).image_of_continuousOn (cv.mono ρsub)
  have ie : InjOn T E := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ e
    rw [lf s (ρsub hs),lf t (ρsub ht)] at e
    rw [a.symm.injOn (rinc (ρsub hs)) (rinc (ρsub ht)) ((g i).injective e)]
  have area : volume.real (v '' Metric.ball (a x) ρ) ≤ A :=
    (measureReal_mono (image_mono Metric.ball_subset_closedBall) ce.measure_lt_top.ne).trans (bdArea E ce ie)
  have close := bd v rv cv iv area _ yd
  have vR : v (a y) ∈ R := Metric.mem_cthickening_of_dist_le _ _ _ _ wl
    (by rw [← center]; exact (close.trans_le (min_le_left _ _)).le)
  have wR : w ∈ R := Metric.self_subset_cthickening _ wl
  have near : dist w (v (a y)) < ε := by
    rw [← center,dist_comm]
    exact close.trans_le (min_le_right _ _)
  have e := ctrl w wR (v (a y)) vR near
  rw [eq,lf _ (sub yd),a.left_inv ys] at e
  exact e

end Plane
end Quasiconformal.Rings

namespace Teichmuller.Gardiner
open Teichmuller.Extremal
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P} {K : ℝ}

/-- The parabolic closed compactification case, namely genus one.
Uniformization of the compactification provides a plane cover even
when the marked punctured surface is hyperbolic. -/
theorem equiRepresentatives_of_parabolic_closed (par : Parabolic S ∅)
    (one : 1 ≤ K) : EquiRepresentatives M N K := by
  classical
  let := N.f.compactSpace
  let : UniformSpace N.X := uniformSpaceOfCompactR1
  obtain ⟨A,hol,p,cov,onto,dp⟩ := External.parabolic_uniformization finite_empty par (N.remark ∅)
  let e : A.X ≃ₜ N.X :=
    (A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))).trans N.f
  have de : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := hol
  choose g eq qc orient iso using fun i : Representatives M N K => i.property
  have H := ringQC_equicontinuous_of_plane_cover (cov.homeomorph_comp e)
    (e.surjective.comp onto) (de.comp dp) one g qc
  change Equicontinuous (fun i : Representatives M N K => ⇑i.val)
  have he : (fun i : Representatives M N K => ⇑i.val) = (fun i x => g i x) := by
    funext i x
    exact (congrArg (fun f : C(M.X,N.X) => f x) (eq i)).symm
  rw [he]
  exact H

theorem equiRepresentatives_of_genus_one (genus : HasTopologicalGenus S 1)
    (one : 1 ≤ K) : EquiRepresentatives M N K :=
  equiRepresentatives_of_parabolic_closed (Or.inr ⟨1,genus,Or.inr ⟨rfl,rfl⟩⟩) one

end Teichmuller.Gardiner
end
