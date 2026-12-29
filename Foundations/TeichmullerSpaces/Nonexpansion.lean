/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.QuasiconformalLift
public import Foundations.SurfaceTopology.FiniteType.SurfaceCover
public import Foundations.TeichmullerSpaces.MarkedPullback

@[expose] public section
/-! # Nonexpansion for a marked finite cover and for its composites with forgetting -/
open Surface Thurston Thurston.Sphere Set
open scoped Thurston.Sphere OnePoint Manifold
namespace Surface
noncomputable section

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic MarkedRiemannSurface.secondCountable

variable {S T : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
  [CompactSpace S] [OrientedSurface S]
  [TopologicalSpace T] [ChartedSpace Plane T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [CompactSpace T] [OrientedSurface T]

namespace FiniteType.MarkedCover
variable (F : MarkedCover S T)

/-- Lift an extremal marking through two holomorphic representatives
of the same topological cover. All preimages of marked points stay marked. -/
theorem nonexpanding (fs : Surface.HasFiniteType S) (ft : Surface.HasFiniteType T) {x y : TeichmullerSpace T F.P}
    {p q : TeichmullerSpace S (F.f ⁻¹' F.P)} (hx : F.Graph x p) (hy : F.Graph y q) :
    Surface.FiniteType.distance p q ≤ Surface.FiniteType.distance x y := by
  let := Surface.FiniteType.metric F.pcf ft
  let := Surface.FiniteType.metric F.finite_source fs
  by_cases e : x = y
  · subst y
    have eq := F.single_valued hx hy
    rw [eq, ← Surface.FiniteType.metric_dist F.pcf ft, ← Surface.FiniteType.metric_dist F.finite_source fs, dist_self, dist_self]
  have gt : 1 < Real.exp (2 * Surface.FiniteType.distance x y) := by
    rw [← Surface.FiniteType.metric_dist F.pcf ft,Real.one_lt_exp_iff]
    exact mul_pos (by norm_num) (dist_pos.mpr e)
  obtain ⟨A,B,rfl,rfl,r⟩ := hx
  obtain ⟨C,D,rfl,rfl,t⟩ := hy
  obtain ⟨h,qc,_,iso⟩ := (External.teich_extremal F.pcf ft A C _).2 le_rfl
  let u := (A.f.trans h).trans C.f.symm
  have hu : SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl T).toContinuousMap F.P := by
    have hi := iso.postcomp C.f.symm
    rw [show C.f.symm.toContinuousMap.comp C.f.toContinuousMap =
        (Homeomorph.refl T).toContinuousMap by ext x; exact C.f.symm_apply_apply _] at hi
    exact hi
  obtain ⟨v,hv,comm⟩ := F.liftsToPreimage u hu
  let k := (B.f.symm.trans v).trans D.f
  have hk : ∀ z, F.inModel C D (k z) = h (F.inModel A B z) := by
    intro z
    change C.f (F.f (D.f.symm (D.f (v (B.f.symm z))))) = _
    rw [Homeomorph.symm_apply_apply,comm]
    exact C.f.apply_symm_apply _
  have qk := Surface.FiniteType.qc_lift r t (F.model_finite C D) gt h k qc hk
  have key : (B.f.trans k).toContinuousMap = D.f.toContinuousMap.comp v.toContinuousMap := by
    ext x
    change D.f (v (B.f.symm (B.f x))) = D.f (v x)
    rw [Homeomorph.symm_apply_apply]
  have le := (External.teich_extremal F.finite_source fs B D _).1 k qk
    (by rw [key]; exact hv.postcomp D.f)
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp le) (by norm_num : (0:ℝ) < 2)

/-- The distance bound persists after retaining just the subset D. -/
theorem forget_nonexpanding (fs : Surface.HasFiniteType S) (ft : Surface.HasFiniteType T) {D : Set S} (sub : D ⊆ F.f ⁻¹' F.P)
    {x y : TeichmullerSpace T F.P}
    {p q : TeichmullerSpace S (F.f ⁻¹' F.P)} (hx : F.Graph x p) (hy : F.Graph y q) :
    Surface.FiniteType.distance (TeichmullerSpace.forget sub p) (TeichmullerSpace.forget sub q) ≤
      Surface.FiniteType.distance x y :=
  (Surface.FiniteType.forget_nonexpanding sub F.finite_source fs p q).trans (F.nonexpanding fs ft hx hy)

theorem thurston_graph (G : ThurstonMap S) (x : TeichmullerSpace S G.P) :
    (ofThurston G).Graph x (G.fullPullback x) := by
  obtain ⟨a,ha,rfl⟩ := sphere_representative G x
  obtain ⟨b,hb,R,_,hr,comm⟩ := proposition_2_2 G ha
  let A := ha.marked G.P
  let B := hb.marked (G.f ⁻¹' G.P)
  have h : (ofThurston G).Graph (TeichmullerSpace.mk A) (TeichmullerSpace.mk B) := by
    refine ⟨A,B,rfl,rfl,?_⟩
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (a ∘ G.f ∘ b.symm)
    have e : a ∘ G.f ∘ b.symm = R := by
      funext z
      simp only [Function.comp_apply,← comm,Homeomorph.apply_symm_apply]
    exact e.symm ▸ hr.mdifferentiable
  exact (full_agrees G h).symm ▸ h

end FiniteType.MarkedCover

/-- The one-step estimate uses the same theorem in every genus. -/
theorem sigma_nonexpanding (F : ThurstonMap S) :
    letI := teichMetric F
    LipschitzWith 1 F.sigma := by
  let := teichMetric F
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,F.sigma_factorization,teichMetric_dist F,teichMetric_dist F,
    ← Surface.FiniteType.distance_sphere F.sphere,← Surface.FiniteType.distance_sphere F.sphere]
  exact (Surface.FiniteType.MarkedCover.ofThurston F).forget_nonexpanding (Or.inl F.sphere) (Or.inl F.sphere) F.P_subset_preimage
    (Surface.FiniteType.MarkedCover.thurston_graph F x) (Surface.FiniteType.MarkedCover.thurston_graph F y)

end
end Surface
