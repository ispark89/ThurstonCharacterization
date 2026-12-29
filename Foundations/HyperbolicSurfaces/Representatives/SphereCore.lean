/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.CompactMonodromy
public import Foundations.SurfaceTopology.Curves.EssentialHomotopy
public import Foundations.RiemannSurfaces.Uniformization

@[expose] public section
open Surface Surface.Curves
/-! Essential loops on a marked sphere cannot become peripheral or
contractible by free homotopy. A compact core therefore suffices to
obtain a periodic geodesic, without any geodesic existence axiom. -/
open Surface Thurston Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace HyperbolicSurface.Representatives

variable {S : Type} [TopologicalSpace S] [T2Space S]
  {P : Set S} {f : ℝ → S}

/-- Every point has a neighborhood in which no loop freely homotopic
to an essential simple loop can be contained. Use the existing
logarithm obstruction instead of a classification theorem for loops. -/
theorem essential_avoids_small (sphere : S ≃ₜ OnePoint ℂ)
    (hf : Simple f) (he : EssentialCurve P (range f)) (p : S) :
    ∃ V : Set S, IsOpen V ∧ p ∈ V ∧
      ∀ g : ℝ → S, Free P f g → ¬ (range g ⊆ V) := by
  let e := sphere
  obtain ⟨F,cf,nf,cw,nw,nlog⟩ := Pants.no_log_between (he.image e rfl) (e p)
  let c := F (e p)
  have a : F (e p) / c ∈ Complex.slitPlane := by simp [c,nw]
  have nb : {z | F (e z) / c ∈ Complex.slitPlane} ∈ 𝓝 p :=
    ((cw.comp e.continuous.continuousAt).div_const c).preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds a)
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp nb
  refine ⟨V,op,mem,fun g free small => ?_⟩
  have av {z : S} (hz : z ∉ P) : e z ∉ e '' P :=
    fun hi => hz (e.injective.mem_set_image.mp hi)
  obtain ⟨v,log⟩ := free.small_log hf (F ∘ e) (cf.comp e.continuous.continuousOn (fun _ m => av m))
    (fun z hz => nf _ (av hz)) c nw (fun t => sub (small (mem_range_self t)))
  let := e.symm.compactSpace
  have cl : IsClosedEmbedding (Subtype.val : range f → S) :=
    (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace).isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨V,hV⟩ := ContinuousMap.exists_extension' cl v
  apply nlog (V.comp e.symm.toContinuousMap)
  rintro _ ⟨z,hz,rfl⟩
  change Complex.exp (V (e.symm (e z))) = _
  rw [e.symm_apply_apply,show V z = v ⟨z,hz⟩ from congrFun hV ⟨z,hz⟩]
  exact log _

/-- A compact subset of the punctured sphere meets every continuous
loop in the essential free homotopy class. -/
theorem essential_compact_core (sphere : S ≃ₜ OnePoint ℂ)
    (fin : P.Finite) (hf : Simple f) (he : EssentialCurve P (range f)) :
    ∃ K : Set S, IsCompact K ∧ K ⊆ Pᶜ ∧
      ∀ g : ℝ → S, Continuous g → Free P f g → ∃ t, g t ∈ K := by
  let := sphere.symm.compactSpace
  obtain ⟨U,hu,dis⟩ := fin.t2_separation
  choose V op mem avoid using essential_avoids_small sphere hf he
  let W (p : S) := U p ∩ V p
  have wo (p) : IsOpen (W p) := (hu p).2.inter (op p)
  have wd : P.PairwiseDisjoint W := fun a ha b hb ne =>
    (dis ha hb ne).mono inter_subset_left inter_subset_left
  let K := (⋃ p ∈ P, W p)ᶜ
  have kp : K ⊆ Pᶜ := by
    intro p hp hP
    exact hp (mem_iUnion₂.mpr ⟨p,hP,(hu p).1,mem p⟩)
  refine ⟨K,(isOpen_biUnion (fun p _ => wo p)).isClosed_compl.isCompact,kp,?_⟩
  intro g cg free
  by_contra! no
  have cover : range g ⊆ ⋃ p ∈ P, W p := by
    rintro _ ⟨t,rfl⟩
    exact not_not.mp (no t)
  obtain ⟨p,hp,hg⟩ := mem_iUnion₂.mp (cover (mem_range_self (0:ℝ)))
  have sub : range g ⊆ W p ∪ ⋃ q ∈ P \ {p}, W q := by
    intro x hx
    obtain ⟨q,hq,hit⟩ := mem_iUnion₂.mp (cover hx)
    by_cases eq : q = p
    · exact Or.inl (eq ▸ hit)
    · exact Or.inr (mem_iUnion₂.mpr ⟨q,⟨hq,eq⟩,hit⟩)
  have dj : Disjoint (W p) (⋃ q ∈ P \ {p}, W q) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (wd hp hq.1 (Ne.symm hq.2)) hx hxq
  rcases (isPreconnected_range cg).subset_or_subset (wo p)
    (isOpen_biUnion fun q _ => wo q) dj sub with yes | no'
  · exact avoid p g free (yes.trans inter_subset_right)
  · exact disjoint_left.mp dj hg (no' (mem_range_self _))

attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

/-- For an essential simple curve of a punctured sphere the hyperbolic
uniformization alone yields a periodic geodesic in its free homotopy
class. This is existence of a (possibly multiply traversed) geodesic;
the simplicity and ambient-isotopy assertions are not used. -/
theorem sphere_periodic_geodesic (sphere : S ≃ₜ OnePoint ℂ)
    (fin : P.Finite) (hf : Simple f) (he : EssentialCurve P (range f))
    (A : UniformizedSurface P) (D : Collar.Cover A.X) :
    ∃ (g : Collar.ClosedGeodesic D) (L : ℝ), 0 < L ∧ Periodic g.path L ∧
      Move P f (fun t => (A.mark (g.path (L*t))).val) := by
  have av (t : ℝ) : f t ∉ P := fun h => disjoint_left.mp he.2.1 (mem_range_self t) h
  let F (t : ℝ) := A.mark.symm ⟨f t,av t⟩
  have cf : Continuous F := A.mark.symm.continuous.comp (hf.cont.subtype_mk _)
  have pf : Periodic F 1 := fun t => congrArg A.mark.symm (Subtype.ext (hf.period t))
  let j (x : A.X) : S := (A.mark x).val
  have cj : Continuous j := continuous_subtypeVal.comp A.mark.continuous
  have mapMove (g : ℝ → A.X) (m : Move ∅ F g) : Move P f (j ∘ g) := by
    obtain ⟨H,_,lp,st,en⟩ := m
    refine ⟨⟨j ∘ H,cj.comp H.continuous⟩,fun z => (A.mark (H z)).property,
      fun t => congrArg j (lp t),fun s => ?_,fun s => congrArg j (en s)⟩
    change j (H (0,s)) = f s
    rw [st]
    simp [j,F]
  have nt (y : A.X) : ¬ Move ∅ F (fun _ => y) := by
    intro m
    obtain ⟨V,op,mem,avoid⟩ := essential_avoids_small sphere hf he (j y)
    exact avoid (fun _ => j y) (free_iff.mpr (Or.inl (mapMove _ m)))
      (by rintro _ ⟨t,rfl⟩; exact mem)
  obtain ⟨K,kc,sub,hits⟩ := essential_compact_core sphere fin hf he
  have emb : IsEmbedding j := Topology.IsEmbedding.subtypeVal.comp A.mark.isEmbedding
  have rangej : range j = Pᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (A.mark y).property
    · intro hx
      exact ⟨A.mark.symm ⟨x,hx⟩,by simp [j]⟩
  have compact : IsCompact (j ⁻¹' K) := by
    apply (emb.isInducing.isCompact_preimage_iff (by rwa [rangej])).mpr kc
  obtain ⟨g,L,lp,pg,mv⟩ := Collar.Cuts.geodesic_of_compact_core D F cf pf
    (j ⁻¹' K) compact nt (by
      intro g cg pg mv
      exact hits (j ∘ g) (cj.comp cg) (free_iff.mpr (Or.inl (mapMove _ mv))))
  exact ⟨g,L,lp,pg,mapMove _ mv⟩

end HyperbolicSurface.Representatives
end
