/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.Attainment
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.OfCompactT2
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
open Quasiconformal.Rings Surface Surface.FiniteType
/-! # Compactness criteria for the marked extremal problem

For a compact surface the uniformity is determined by its topology.
Equicontinuity at a single bound gives a compact closure. If both
directions are equicontinuous, the joint limit is a homeomorphism
preserving each marked point in the given coordinates. We isolate
the remaining stability conditions at such homeomorphic limits. -/
open Surface Thurston Set Topology Filter
noncomputable section
namespace Teichmuller.Extremal

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.analytic

variable {M N : MarkedRiemannSurface S P} {K K₀ : ℝ}

/-- The graph of inversion, restricted to the marked QC sublevel. -/
def RepresentativePairs (M N : MarkedRiemannSurface S P) (K : ℝ) :
    Set (C(M.X,N.X) × C(N.X,M.X)) :=
  {p | ∃ g : M.X ≃ₜ N.X, (g.toContinuousMap,g.symm.toContinuousMap) = p ∧
    RingQC K g ∧ IsOrientationPreservingMarking (M.f.trans g) ∧
    SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P}

theorem representativePairs_fst :
    Prod.fst '' RepresentativePairs M N K = Representatives M N K := by
  ext u
  constructor
  · rintro ⟨_,⟨g,rfl,h⟩,rfl⟩
    exact ⟨g,rfl,h⟩
  · rintro ⟨g,rfl,h⟩
    exact ⟨_,⟨g,rfl,h⟩,rfl⟩

theorem representativePairs_subset (le : K ≤ K₀) :
    RepresentativePairs M N K ⊆ Representatives M N K₀ ×ˢ Representatives N M K₀ := by
  rintro _ ⟨g,rfl,q,o,i⟩
  exact ⟨⟨g,rfl,q.mono le,o,i⟩,
    ⟨g.symm,rfl,(q.mono le).inverse M.f M.orientation o,inverse_marking M N g o i⟩⟩

variable [CompactSpace S]

/-- Equicontinuity of marked maps at a fixed distortion bound. -/
def EquiRepresentatives (M N : MarkedRiemannSurface S P) (K : ℝ) : Prop :=
  letI := N.f.compactSpace
  letI : UniformSpace N.X := uniformSpaceOfCompactR1
  Equicontinuous (fun u : Representatives M N K => ⇑u.val)

theorem EquiRepresentatives.compact_closure (eq : EquiRepresentatives M N K) :
    IsCompact (closure (Representatives M N K)) := by
  let := M.f.compactSpace
  let := N.f.compactSpace
  let : UniformSpace N.X := uniformSpaceOfCompactR1
  have emb : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact
      (α := M.X) (β := N.X)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  change Equicontinuous (fun u : Representatives M N K => ⇑u.val) at eq
  exact ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun u : C(M.X,N.X) => ⇑u) (fun _ h => h) emb
    (fun s _ => eq.equicontinuousOn s) (fun _ _ _ _ => ⟨univ,isCompact_univ,fun _ _ => trivial⟩)

/-- Equicontinuity is only used at the largest bound. -/
theorem EquiRepresentatives.compact_of_closed (eq : EquiRepresentatives M N K₀)
    (le : K ≤ K₀) (cl : IsClosed (Representatives M N K)) :
    IsCompact (Representatives M N K) :=
  eq.compact_closure.of_isClosed_subset cl ((representatives_mono le).trans subset_closure)

theorem attainment_of_equicontinuous (ex : RepresentsQC M N K₀)
    (eq : EquiRepresentatives M N K₀)
    (cl : ∀ K ≤ K₀, IsClosed (Representatives M N K)) :
    ∃ L, RepresentsQC M N L ∧ ∀ J, RepresentsQC M N J → L ≤ J :=
  attainment_of_compact ex (fun K h => eq.compact_of_closed h (cl K h))

/-- Limits in the product of the compact-open function spaces consist of
mutually inverse maps with the prescribed values on the marked set. -/
theorem representativePairs_limit {p : C(M.X,N.X) × C(N.X,M.X)}
    (hp : p ∈ closure (RepresentativePairs M N K)) :
    ∃ g : M.X ≃ₜ N.X, (g.toContinuousMap,g.symm.toContinuousMap) = p ∧
      ∀ x ∈ P, g (M.f x) = N.f x := by
  let := M.f.compactSpace
  let := N.f.compactSpace
  have left (x : M.X) : p.2 (p.1 x) = x := by
    have cl : IsClosed {v : C(M.X,N.X) × C(N.X,M.X) | v.2 (v.1 x) = x} :=
      isClosed_eq (continuous_snd.eval (continuous_fst.eval_const x)) continuous_const
    refine closure_minimal ?_ cl hp
    rintro _ ⟨g,rfl,_⟩
    exact g.symm_apply_apply x
  have right (y : N.X) : p.1 (p.2 y) = y := by
    have cl : IsClosed {v : C(M.X,N.X) × C(N.X,M.X) | v.1 (v.2 y) = y} :=
      isClosed_eq (continuous_fst.eval (continuous_snd.eval_const y)) continuous_const
    refine closure_minimal ?_ cl hp
    rintro _ ⟨g,rfl,_⟩
    exact g.apply_symm_apply y
  let g : M.X ≃ₜ N.X :=
    ⟨⟨p.1,p.2,left,right⟩,p.1.continuous,p.2.continuous⟩
  refine ⟨g,rfl,?_⟩
  intro x hx
  have cl : IsClosed {v : C(M.X,N.X) × C(N.X,M.X) | v.1 (M.f x) = N.f x} :=
    isClosed_eq (continuous_fst.eval_const _) continuous_const
  refine closure_minimal ?_ cl hp
  rintro _ ⟨h,rfl,_,_,H,_⟩
  exact (H.eq_fst 0 hx).symm.trans (H.eq_snd 0 hx)

/-- The remaining limit property is tested only on a homeomorphism with
the right marked values. Both sequences converge in the compact-open
topology. No convergence of a derivative is required. -/
def StableRepresentativeLimits (M N : MarkedRiemannSurface S P) (K : ℝ) : Prop :=
  ∀ (g : ℕ → M.X ≃ₜ N.X) (h : M.X ≃ₜ N.X),
    (∀ n, RingQC K (g n) ∧ IsOrientationPreservingMarking (M.f.trans (g n)) ∧
      SurfaceIsotopicRel (M.f.trans (g n)).toContinuousMap N.f.toContinuousMap P) →
    Tendsto (fun n => (g n).toContinuousMap) atTop (𝓝 h.toContinuousMap) →
    Tendsto (fun n => (g n).symm.toContinuousMap) atTop (𝓝 h.symm.toContinuousMap) →
    (∀ x ∈ P, h (M.f x) = N.f x) →
    RingQC K h ∧ IsOrientationPreservingMarking (M.f.trans h) ∧
      SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P

theorem StableRepresentativeLimits.closed_pairs (stable : StableRepresentativeLimits M N K) :
    IsClosed (RepresentativePairs M N K) := by
  let := M.f.compactSpace
  let := N.f.compactSpace
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨h,rfl,marks⟩ := representativePairs_limit hp
  obtain ⟨s,mem,lim⟩ := mem_closure_iff_seq_limit.mp hp
  choose g eq hg using mem
  have lim' : Tendsto (fun n => ((g n).toContinuousMap,(g n).symm.toContinuousMap)) atTop
      (𝓝 (h.toContinuousMap,h.symm.toContinuousMap)) := by
    simpa only [eq] using lim
  exact ⟨h,rfl,stable g h hg lim'.fst_nhds lim'.snd_nhds marks⟩

theorem compact_representativePairs (eq : EquiRepresentatives M N K₀)
    (rev : EquiRepresentatives N M K₀) (le : K ≤ K₀)
    (stable : StableRepresentativeLimits M N K) :
    IsCompact (RepresentativePairs M N K) := by
  apply (eq.compact_closure.prod rev.compact_closure).of_isClosed_subset stable.closed_pairs
  exact (representativePairs_subset le).trans (Set.prod_mono subset_closure subset_closure)

theorem compact_representatives (eq : EquiRepresentatives M N K₀)
    (rev : EquiRepresentatives N M K₀) (le : K ≤ K₀)
    (stable : StableRepresentativeLimits M N K) :
    IsCompact (Representatives M N K) := by
  rw [← representativePairs_fst]
  exact (compact_representativePairs eq rev le stable).image continuous_fst

/-- The reverse bound used in compactness comes from the forward map
by inversion. Reverse equicontinuity is a property of the entire
opposite family and assumes no reverse extremizer. -/
theorem attainment_of_stable_limits (ex : RepresentsQC M N K₀)
    (eq : EquiRepresentatives M N K₀) (rev : EquiRepresentatives N M K₀)
    (stable : ∀ K ≤ K₀, StableRepresentativeLimits M N K) :
    ∃ L, RepresentsQC M N L ∧ ∀ J, RepresentsQC M N J → L ≤ J :=
  attainment_of_compact ex fun K h => compact_representatives eq rev h (stable K h)

end Teichmuller.Extremal
end
