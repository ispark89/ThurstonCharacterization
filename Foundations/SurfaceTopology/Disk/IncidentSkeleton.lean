/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.AffineEdgeStrip

@[expose] public section
open Set Function Topology Metric Surface
open scoped unitInterval UpperHalfPlane Manifold ContDiff
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- Finite embedded graph data for a skeleton. Duplicate edges are
removed by indexing the edges by their distinct images. -/
structure IncidentSkeleton (G : Set S) where
  V : Set S
  finiteV : V.Finite
  κ : Type
  finiteκ : Finite κ
  x : κ → S
  y : κ → S
  a : ∀ j, Path (x j) (y j)
  inj : ∀ j, Injective (a j)
  endpoints : ∀ j, x j ∈ V ∧ y j ∈ V
  vertex_intersection : ∀ j, V ∩ range (a j) ⊆ {x j,y j}
  incidence : ∀ i j, i ≠ j → range (a i) ∩ range (a j) ⊆ {x i,y i} ∩ {x j,y j}
  distinct : Injective (fun j => range (a j))
  cover : G = V ∪ ⋃ j, range (a j)

/-- The finite skeleton retains its original parametrizations and
each edge admits an embedded two-sided strip. -/
def IncidentSkeleton.HasEdgeStrips {G : Set S} (K : IncidentSkeleton G) : Prop :=
  ∀ i, ∃ H : C(I × ℝ,S), Injective H ∧ ∀ t, H (t,0) = K.a i t

omit [CompactSpace S] in
/-- Turn finite Voronoi bisector data into a genuine finite graph,
with all isolated points included in its vertex set. -/
theorem finite_incident_bisector_skeleton {E J₀ : Type} [MetricSpace E] [Finite J₀]
    (F : AffineDistanceCoordinates E) {T : E → S} (deck : IsometricDeckTransitive T)
    {K : Set S} (a b : J₀ → E)
    (ha : ∀ i, a i ∈ T ⁻¹' K) (hb : ∀ i, b i ∈ T ⁻¹' K)
    (cases : ∀ i, T '' metricBisector (T ⁻¹' K) (a i) (b i) = ∅ ∨
      (∃ w, T '' metricBisector (T ⁻¹' K) (a i) (b i) = {w}) ∨
      Nonempty (ProjectedBisectorArc F T K (a i) (b i))) :
    ∃ G : IncidentSkeleton (⋃ i, T '' metricBisector (T ⁻¹' K) (a i) (b i)),
      (∀ i (p : ProjectedBisectorArc F T K (a i) (b i)),
        ∃ H : C(I × ℝ,S), Injective H ∧ ∀ t, H (t,0) = p.path t) →
      G.HasEdgeStrips := by
  classical
  let L (i : J₀) := T '' metricBisector (T ⁻¹' K) (a i) (b i)
  let J := {i : J₀ // Nonempty (ProjectedBisectorArc F T K (a i) (b i))}
  let p (j : J) : ProjectedBisectorArc F T K (a j.val) (b j.val) := j.property.some
  let κ := range (fun j : J => range (p j).path)
  have fκ : κ.Finite := finite_range _
  let X (j : κ) : J := j.property.choose
  have Xeq (j : κ) : range (p (X j)).path = j.val := j.property.choose_spec
  let x (j : κ) := (p (X j)).u
  let y (j : κ) := (p (X j)).v
  let q (j : κ) := (p (X j)).path
  let Z := {i : J₀ // ¬ Nonempty (ProjectedBisectorArc F T K (a i) (b i))}
  let V := range x ∪ range y ∪ ⋃ i : Z, L i.val
  have fz (i : Z) : (L i.val).Finite := by
    rcases cases i.val with e|⟨w,e⟩|h
    · rw [show L i.val = ∅ from e]; exact finite_empty
    · rw [show L i.val = {w} from e]; exact finite_singleton _
    · exact (i.property h).elim
  have inc (i j : κ) (ne : i ≠ j) :
      range (q i) ∩ range (q j) ⊆ {x i,y i} ∩ {x j,y j} := by
    rcases ProjectedBisectorArc.incidence deck (ha (X i).val) (hb (X i).val)
      (ha (X j).val) (hb (X j).val) (p (X i)) (p (X j)) with e|h
    · exact (ne (Subtype.ext ((Xeq i).symm.trans (e.trans (Xeq j))))).elim
    · exact h
  have ve (j : κ) : V ∩ range (q j) ⊆ {x j,y j} := by
    intro z hz
    rcases hz.1 with (⟨i,rfl⟩|⟨i,rfl⟩)|h
    · by_cases e : i = j
      · exact Or.inl (congrArg x e)
      · exact (inc i j e ⟨⟨0,(q i).source⟩,hz.2⟩).2
    · by_cases e : i = j
      · exact Or.inr (congrArg y e)
      · exact (inc i j e ⟨⟨1,(q i).target⟩,hz.2⟩).2
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rcases cases i.val with emp|⟨w,one⟩|arc
      · exact (show z ∈ (∅ : Set S) from emp ▸ hi).elim
      · obtain ⟨t,et⟩ := hz.2
        have eq : z = w := mem_singleton_iff.mp (one ▸ hi)
        by_cases e0 : t = 0
        · exact Or.inl (et.symm.trans ((congrArg (q j) e0).trans (q j).source))
        by_cases e1 : t = 1
        · exact Or.inr (et.symm.trans ((congrArg (q j) e1).trans (q j).target))
        exact (ProjectedBisectorArc.avoid_singleton_interior deck (ha (X j).val)
          (ha i.val) (hb i.val) (p (X j)) one t
          (lt_of_le_of_ne bot_le (Ne.symm e0)) (lt_of_le_of_ne le_top e1) (et.trans eq)).elim
      · exact (i.property arc).elim
  refine ⟨⟨V,((finite_range x).union (finite_range y)).union (finite_iUnion fz),
    κ,fκ,x,y,q,fun j => (p (X j)).injective,
    fun j => ⟨Or.inl (Or.inl (mem_range_self j)),Or.inl (Or.inr (mem_range_self j))⟩,ve,inc,
    fun i j h => Subtype.ext ((Xeq i).symm.trans (h.trans (Xeq j))),?_⟩,?_⟩
  · ext z
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      by_cases h : Nonempty (ProjectedBisectorArc F T K (a i) (b i))
      · let j : J := ⟨i,h⟩
        let k : κ := ⟨range (p j).path,mem_range_self j⟩
        have hz : z ∈ range (p j).path := (p j).face.symm ▸ hi
        have hk : z ∈ k.val := hz
        exact Or.inr (mem_iUnion.mpr ⟨k,(Xeq k).symm ▸ hk⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))
    · intro h
      have ar (j : κ) : range (q j) ⊆ ⋃ i, L i := by
        intro w hw
        have he : w ∈ T '' metricBisector (T ⁻¹' K) (a (X j).val) (b (X j).val) :=
          (p (X j)).face ▸ hw
        exact mem_iUnion.mpr ⟨(X j).val,he⟩
      rcases h with ((⟨j,rfl⟩|⟨j,rfl⟩)|hz)|hz
      · exact ar j ⟨0,(q j).source⟩
      · exact ar j ⟨1,(q j).target⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨i.val,hi⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        exact ar j hj
  · intro strip j
    exact strip (X j).val (p (X j))

omit [CompactSpace S] in
/-- Apply finite graph assembly to the exact bisectors in the
boundary formula of a finite Voronoi cell decomposition. -/
theorem incident_skeleton_of_bisectors {E ι : Type} [MetricSpace E] [Finite ι]
    (F : AffineDistanceCoordinates E) {T : E → S} (deck : IsometricDeckTransitive T)
    (D : ι → IsotopyCell S) (K : Set S) (a : ι → E) (N : ι → Set E)
    (al : ∀ i, a i ∈ T ⁻¹' K) (nf : ∀ i, (N i).Finite)
    (ns : ∀ i, N i ⊆ (T ⁻¹' K) \ {a i})
    (bd : ∀ i, frontier (D i).A =
      ⋃ b ∈ N i, T '' metricBisector (T ⁻¹' K) (a i) b)
    (cases : ∀ i b, b ∈ N i → T '' metricBisector (T ⁻¹' K) (a i) b = ∅ ∨
      (∃ w, T '' metricBisector (T ⁻¹' K) (a i) b = {w}) ∨
      Nonempty (ProjectedBisectorArc F T K (a i) b)) :
    ∃ G : IncidentSkeleton (⋃ i, frontier (D i).A),
      (∀ i b, b ∈ N i → ∀ p : ProjectedBisectorArc F T K (a i) b,
        ∃ H : C(I × ℝ,S), Injective H ∧ ∀ t, H (t,0) = p.path t) →
      G.HasEdgeStrips := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) := (nf i).fintype
  let J := Σ i : ι, N i
  have eq : (⋃ i, frontier (D i).A) =
      ⋃ j : J, T '' metricBisector (T ⁻¹' K) (a j.1) j.2.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [bd i] at hi
      obtain ⟨b,hb⟩ := mem_iUnion.mp hi
      obtain ⟨hn,hm⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨⟨i,⟨b,hn⟩⟩,hm⟩
    · intro hz
      obtain ⟨⟨i,b⟩,hb⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i,(bd i).symm ▸ mem_iUnion.mpr ⟨b.val,mem_iUnion.mpr ⟨b.property,hb⟩⟩⟩
  rw [eq]
  obtain ⟨G,hG⟩ := finite_incident_bisector_skeleton F deck (fun j : J => a j.1) (fun j => j.2.val)
    (fun j => al j.1) (fun j => (ns j.1 j.2.property).1)
    (fun j => cases j.1 j.2.val j.2.property)
  exact ⟨G,fun strip => hG (fun j p => strip j.1 j.2.val j.2.property p)⟩

/-- Exact finite graph skeleton for a compact Euclidean quotient. -/
theorem plane_marked_cell_decomposition_with_incidence {T : ℂ → S} (cov : IsCoveringMap T)
    (onto : Surjective T)
    (tr : ∀ u v : ℂ, T u = T v → ∀ z, T (z+(v-u)) = T z)
    {P : Set S} (fin : P.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∃ G : IncidentSkeleton (⋃ i, frontier (D i).A), G.HasEdgeStrips := by
  classical
  have deck : IsometricDeckTransitive T := by
    intro u v eq
    refine ⟨Homeomorph.addRight (v-u),isometry_add_right _,?_,tr u v eq⟩
    change u+(v-u) = v
    ring
  have geo (L : Set ℂ) (a : ℂ) {r : ℝ}
      (cp : IsCompact (metricVoronoi L a)) (ha : a ∈ interior (metricVoronoi L a))
      (small : metricVoronoi L a ⊆ ball a r) (inj : InjOn T (ball a r)) :
      ∃ D : IsotopyCell S, D.A = T '' metricVoronoi L a ∧
        interior D.A = T '' interior (metricVoronoi L a) ∧ (D.e diskCenter).val = T a :=
    convex_projected_cell cov.continuous cov.isOpenMap cp (voronoi_convex L a) isOpen_ball small inj ha
  obtain ⟨ι,fi,D,cover,overlap,marks,K,edges⟩ := metric_marked_cell_decomposition cov onto deck geo
    (fun L a b z hb ne hz => voronoi_strict hb ne hz) fin
  let := fi
  choose a N al nf ns eq cp inj bd using edges
  obtain ⟨G,hG⟩ := incident_skeleton_of_bisectors planeDistanceCoordinates deck
    D K a N al nf ns bd (fun i b hb => plane_projected_bisector_cases cov.continuous (cp i) (inj i)
      (Ne.symm (ns i hb).2))
  exact ⟨ι,fi,D,cover,overlap,marks,G,hG (fun i b hb p =>
    p.two_sided_strip (Homeomorph.Set.univ ℂ).symm isOpen_univ (fun _ => rfl)
      cov.continuous cov.isLocalHomeomorph.isLocallyInjective (cp i) (inj i))⟩

/-- Exact finite graph skeleton for a compact hyperbolic quotient. -/
theorem hyperbolic_marked_cell_decomposition_with_incidence {X : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (C : Surface.Collar.Cover X) (e : X ≃ₜ S) {P : Set S} (fin : P.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∃ G : IncidentSkeleton (⋃ i, frontier (D i).A), G.HasEdgeStrips := by
  classical
  let T : ℍ → S := fun z => e (C.proj z.coe)
  have ct : Continuous T := ((C.covering.comp_homeomorph halfPlaneHomeomorph).homeomorph_comp e).continuous
  have deck : IsometricDeckTransitive T := by
    intro u v h
    obtain ⟨k,ki,kv,dk⟩ := hyperbolic_cover_deck C u v (e.injective h)
    exact ⟨k,ki,kv,fun z => congrArg e (dk z)⟩
  obtain ⟨ι,fi,D,cover,overlap,marks,K,edges⟩ := hyperbolic_marked_cell_decomposition C e fin
  let := fi
  choose a N al nf ns eq cp inj bd using edges
  obtain ⟨G,hG⟩ := incident_skeleton_of_bisectors kleinDistanceCoordinates deck
    D K a N al nf ns bd (fun i b hb => klein_projected_bisector_cases ct (cp i) (inj i)
      (Ne.symm (ns i hb).2))
  have loc : IsLocallyInjective T :=
    ((C.covering.comp_homeomorph halfPlaneHomeomorph).homeomorph_comp e).isLocalHomeomorph.isLocallyInjective
  exact ⟨ι,fi,D,cover,overlap,marks,G,hG (fun i b hb p =>
    p.two_sided_strip kleinHomeomorph isOpen_ball (fun _ => rfl) ct loc (cp i) (inj i))⟩

end Surface.Disk

namespace Teichmuller.Gardiner
open Surface.Disk Surface.FiniteType Thurston Quasiconformal.Rings
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}

/-- In positive genus the marked cell decomposition has a genuine
finite graph as its skeleton, and marks are in cell interiors. -/
theorem marked_cell_decomposition_with_incidence_positive_genus
    (M : MarkedRiemannSurface S P) (fin : P.Finite) {g : ℕ}
    (genus : HasTopologicalGenus S g) (pos : 0 < g) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∃ G : IncidentSkeleton (⋃ i, frontier (D i).A), G.HasEdgeStrips := by
  rcases g with _|(_|g)
  · omega
  · have par : Parabolic S ∅ := Or.inr ⟨1,genus,Or.inr ⟨rfl,rfl⟩⟩
    obtain ⟨A,hol,p,cov,onto,dp⟩ := External.parabolic_uniformization finite_empty par (M.remark ∅)
    let e : A.X ≃ₜ S := A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))
    exact plane_marked_cell_decomposition_with_incidence (T := e ∘ p) (cov.homeomorph_comp e)
      (e.surjective.comp onto) (fun u v eq z =>
        congrArg e (plane_cover_translation cov dp (e.injective eq) z)) fin
  · have neg : Negative S ∅ := Or.inr ⟨g+2,genus,by unfold IsHyperbolicType; omega⟩
    obtain ⟨A,_,⟨C⟩⟩ := External.hyperbolic_uniformization finite_empty neg (M.remark ∅)
    let e : A.X ≃ₜ S := A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))
    exact hyperbolic_marked_cell_decomposition_with_incidence C e fin

end Teichmuller.Gardiner
end
