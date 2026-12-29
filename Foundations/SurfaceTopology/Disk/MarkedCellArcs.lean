/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VoronoiEdges

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped Convex unitInterval Manifold ContDiff
noncomputable section
namespace Surface.Disk

/-- Euclidean bisectors are affine lines. -/
theorem plane_dist_eq_affine (z a b : ℂ) :
    dist z a = dist z b ↔
      2*(b.re-a.re)*z.re+2*(b.im-a.im)*z.im =
        b.re^2+b.im^2-a.re^2-a.im^2 := by
  rw [dist_eq_norm,dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im]
  constructor <;> intro h <;> nlinarith

theorem plane_bisector_segment {L : Set ℂ} {a b : ℂ}
    (cp : IsCompact (metricVoronoi L a)) (ne : a ≠ b) :
    let B := {z ∈ metricVoronoi L a | dist z a = dist z b}
    B = ∅ ∨ ∃ x ∈ B, ∃ y ∈ B, B = segment ℝ x y := by
  dsimp only
  let B : Set ℂ := {z ∈ metricVoronoi L a | dist z a = dist z b}
  rcases B.eq_empty_or_nonempty with em|nonempty
  · exact Or.inl em
  have eq : B = voronoi L a ∩ (voronoi {b} a ∩ voronoi {a} b) := by
    ext z
    simp only [B,metricVoronoi,voronoi,mem_ofPred_eq,mem_inter_iff,mem_singleton_iff]
    constructor
    · rintro ⟨h,e⟩
      exact ⟨h,fun w hw => hw.symm ▸ e.le,fun w hw => hw.symm ▸ e.ge⟩
    · rintro ⟨h,h₁,h₂⟩
      exact ⟨h,le_antisymm (h₁ b rfl) (h₂ a rfl)⟩
  have cB : IsCompact B := cp.of_isClosed_subset
    ((metricVoronoi_closed L a).inter (isClosed_eq (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const))) (fun _ h => h.1)
  have conv : Convex ℝ B := by
    rw [eq]
    exact (voronoi_convex L a).inter ((voronoi_convex {b} a).inter (voronoi_convex {a} b))
  have nz : 2*(b.re-a.re) ≠ 0 ∨ 2*(b.im-a.im) ≠ 0 := by
    by_contra! h
    apply ne
    exact Complex.ext (by linarith [h.1]) (by linarith [h.2])
  exact Or.inr (compact_convex_segment_of_line cB conv nonempty nz
    (fun w hw => (plane_dist_eq_affine w a b).mp hw.2))

theorem plane_bisector_arc {S : Type} [TopologicalSpace S] {T : ℂ → S}
    (ct : Continuous T) {L : Set ℂ} {a b : ℂ}
    (cp : IsCompact (metricVoronoi L a)) (inj : InjOn T (metricVoronoi L a)) (ne : a ≠ b) :
    ArcPiece (T '' {z ∈ metricVoronoi L a | dist z a = dist z b}) := by
  rcases plane_bisector_segment cp ne with em|⟨x,hx,y,hy,eq⟩
  · exact Or.inl (by rw [em,image_empty])
  rw [eq]
  by_cases exy : x = y
  · subst y
    exact Or.inr (Or.inl ⟨T x,by simp⟩)
  · right
    right
    let p := Path.segment x y
    refine ⟨T x,T y,p.map ct,?_,?_⟩
    · intro t s e
      have pm (t : I) : p t ∈ metricVoronoi L a := by
        have h : p t ∈ {z ∈ metricVoronoi L a | dist z a = dist z b} := by
          rw [eq,← Path.range_segment]
          exact mem_range_self _
        exact h.1
      exact Path.segment_injective_of_ne exy (inj (pm t) (pm s) e)
    · change range (T ∘ p) = _
      rw [range_comp,Path.range_segment]

/-- A finite family of finite bisector sets gives an actual finite
family of topological arc pieces covering the skeleton. -/
theorem finite_arc_family_of_bisectors {E S ι : Type} [MetricSpace E] [TopologicalSpace S]
    [Finite ι] {T : E → S} (D : ι → IsotopyCell S)
    (a : ι → E) (L N : ι → Set E) (nf : ∀ i, (N i).Finite)

    (bd : ∀ i, frontier (D i).A =
      ⋃ b ∈ N i, T '' {z ∈ metricVoronoi (L i) (a i) | dist z (a i) = dist z b})
    (arc : ∀ i b, b ∈ N i → ArcPiece (T '' {z ∈ metricVoronoi (L i) (a i) | dist z (a i) = dist z b})) :
    ∃ (κ : Type) (_ : Finite κ) (B : κ → Set S),
      (∀ j, ArcPiece (B j)) ∧ (⋃ i, frontier (D i).A) = ⋃ j, B j := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) := (nf i).fintype
  let κ := Σ i : ι, N i
  let B (j : κ) : Set S := T '' {z ∈ metricVoronoi (L j.1) (a j.1) | dist z (a j.1) = dist z j.2.val}
  refine ⟨κ,Finite.of_fintype κ,B,fun j => arc j.1 j.2.val j.2.property,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [bd i] at hi
    obtain ⟨b,hb⟩ := mem_iUnion.mp hi
    obtain ⟨hn,hm⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨⟨i,⟨b,hn⟩⟩,hm⟩
  · intro hx
    obtain ⟨⟨i,b⟩,hb⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(bd i).symm ▸ mem_iUnion.mpr ⟨b.val,mem_iUnion.mpr ⟨b.property,hb⟩⟩⟩

/-- Genus-one covering case: use the common metric construction and
Euclidean segments; no extra assumption about a lattice basis. -/
theorem plane_marked_cell_decomposition_with_arcs {S : Type} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] {T : ℂ → S} (cov : IsCoveringMap T)
    (onto : Surjective T)
    (deck : ∀ u v : ℂ, T u = T v → ∀ z, T (z+(v-u)) = T z)
    {P : Set S} (fin : P.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∃ (κ : Type) (_ : Finite κ) (B : κ → Set S),
        (∀ j, ArcPiece (B j)) ∧ (⋃ i, frontier (D i).A) = ⋃ j, B j := by
  classical
  have dt : IsometricDeckTransitive T := by
    intro u v eq
    refine ⟨Homeomorph.addRight (v-u),isometry_add_right _,?_,deck u v eq⟩
    change u+(v-u) = v
    ring
  have geo (L : Set ℂ) (a : ℂ) {r : ℝ}
      (cp : IsCompact (metricVoronoi L a)) (ha : a ∈ interior (metricVoronoi L a))
      (small : metricVoronoi L a ⊆ ball a r) (inj : InjOn T (ball a r)) :
      ∃ D : IsotopyCell S, D.A = T '' metricVoronoi L a ∧
        interior D.A = T '' interior (metricVoronoi L a) ∧ (D.e diskCenter).val = T a :=
    convex_projected_cell cov.continuous cov.isOpenMap cp (voronoi_convex L a) isOpen_ball small inj ha
  obtain ⟨ι,fi,D,cover,overlap,mark,edges⟩ := metric_marked_cell_decomposition cov onto dt geo
    (fun L a b z hb ne hz => voronoi_strict hb ne hz) fin
  let := fi
  obtain ⟨K,edges⟩ := edges
  choose a N al nf ns eq cp inj bd using edges
  let L : ι → Set _ := fun _ => T ⁻¹' K
  exact ⟨ι,fi,D,cover,overlap,mark,finite_arc_family_of_bisectors D a L N nf bd
    (fun i b hb => plane_bisector_arc cov.continuous (cp i) (inj i) (Ne.symm (ns i hb).2))⟩

/-- The boundary of an isotopy cell is the union of two injective
parametrized arcs. This covers the sphere case without using Voronoi. -/
theorem IsotopyCell.boundary_two_arcs {S : Type} [TopologicalSpace S] [T2Space S]
    (D : IsotopyCell S) :
    ∃ B : Bool → Set S, (∀ j, ArcPiece (B j)) ∧ frontier D.A = ⋃ j, B j := by
  let f : Circle → S := fun x => (D.e ⟨x.val, sphere_subset_closedBall x.property⟩).val
  have cf : Continuous f := continuous_subtypeVal.comp (D.e.continuous.comp
    (continuous_subtypeVal.subtype_mk _))
  have fi : Injective f := fun x y h => Subtype.ext (congrArg (fun z : UnitDisk => z.val)
    (D.e.injective (Subtype.ext h)))
  have fr : range f = frontier D.A := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (D.boundary _).mpr (Circle.norm_coe x)
    · intro hz
      let w := D.e.symm ⟨z,(D.closed.closure_subset (frontier_subset_closure hz))⟩
      have hw : (D.e w).val = z := congrArg Subtype.val (D.e.apply_symm_apply _)
      have n : ‖w.val‖ = 1 := (D.boundary w).mp (by rwa [hw])
      exact ⟨⟨w.val,mem_sphere_zero_iff_norm.mpr n⟩,hw⟩
  have ne : (1:Circle) ≠ -1 := by
    intro eq
    have h := congrArg (fun z : Circle => z.val) eq
    change (1:ℂ) = -1 at h
    norm_num at h
  let B : Bool → Set S := fun j =>
    if j then range ((Circle.path (1:Circle) (-1)).map cf)
    else range ((Circle.path (-1:Circle) 1).map cf)
  refine ⟨B,?_,?_⟩
  · intro j
    cases j
    · exact Or.inr (Or.inr ⟨_,_,(Circle.path (-1:Circle) 1).map cf,
        fi.comp (Circle.path_injective_of_ne ne.symm),rfl⟩)
    · exact Or.inr (Or.inr ⟨_,_,(Circle.path (1:Circle) (-1)).map cf,
        fi.comp (Circle.path_injective_of_ne ne),rfl⟩)
  rw [← fr]
  have eq := Circle.range_path_union_range_path ne
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    have mem : x ∈ range (Circle.path (1:Circle) (-1)) ∪ range (Circle.path (-1:Circle) 1) :=
      eq.symm ▸ mem_univ x
    rcases mem with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact mem_iUnion.mpr ⟨true,t,rfl⟩
    · exact mem_iUnion.mpr ⟨false,t,rfl⟩
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    cases j <;> obtain ⟨t,rfl⟩ := hj
    all_goals exact mem_range_self _

end Surface.Disk

namespace Teichmuller.Gardiner
open Surface.Disk Surface.FiniteType Thurston Quasiconformal.Rings
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- Every finite type marked surface admits the disk decomposition used
in Alexander's face correction, and its skeleton is a finite union of
actual parametrized embedded arcs (allowing empty/discrete pieces).
The separate incidence and corridor conditions for edge straightening
are not assumed by this existence result. -/
theorem marked_cell_decomposition_with_arcs_of_genus (M : MarkedRiemannSurface S P)
    (fin : P.Finite) {g : ℕ} (genus : HasTopologicalGenus S g) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P →
        y.val ∈ frontier (D i).A ∨ (D i).e.symm y = diskCenter) ∧
      ∃ (κ : Type) (_ : Finite κ) (B : κ → Set S),
        (∀ j, ArcPiece (B j)) ∧ (⋃ i, frontier (D i).A) = ⋃ j, B j := by
  classical
  rcases g with _|(_|g)
  · obtain ⟨e,_,_⟩ := (Surface.External.spherical_uniformization finite_empty (M.remark ∅))
      ⟨rfl,Or.inr genus⟩
    obtain ⟨D,cover,overlap,marks⟩ := marked_sphere_cell_decomposition fin ⟨M.f.trans e⟩
    choose B arc eq using fun i : Bool => (D i).boundary_two_arcs
    refine ⟨Bool,inferInstance,D,cover,overlap,fun i y hy => Or.inl (marks i hy),
      Bool × Bool,inferInstance,fun j => B j.1 j.2,fun j => arc j.1 j.2,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [eq i] at hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨(i,j),hj⟩
    · intro hx
      obtain ⟨⟨i,j⟩,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,(eq i).symm ▸ mem_iUnion.mpr ⟨j,hj⟩⟩
  · have par : Parabolic S ∅ := Or.inr ⟨1,genus,Or.inr ⟨rfl,rfl⟩⟩
    obtain ⟨A,hol,p,cov,onto,dp⟩ := External.parabolic_uniformization finite_empty par (M.remark ∅)
    let e : A.X ≃ₜ S := A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))
    obtain ⟨ι,fi,D,cv,overlap,marks,arcs⟩ :=
      plane_marked_cell_decomposition_with_arcs (T := e ∘ p) (cov.homeomorph_comp e)
        (e.surjective.comp onto) (fun u v eq z =>
          congrArg e (plane_cover_translation cov dp (e.injective eq) z)) fin
    exact ⟨ι,fi,D,cv,overlap,fun i y hy => Or.inr (marks i y hy),arcs⟩
  · have neg : Negative S ∅ := Or.inr ⟨g+2,genus,by unfold IsHyperbolicType; omega⟩
    obtain ⟨A,_,⟨C⟩⟩ := External.hyperbolic_uniformization finite_empty neg (M.remark ∅)
    let e : A.X ≃ₜ S := A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))
    obtain ⟨ι,fi,D,cover,overlap,marks,arcs⟩ := hyperbolic_marked_cell_decomposition_with_arcs C e fin
    exact ⟨ι,fi,D,cover,overlap,fun i y hy => Or.inr (marks i y hy),arcs⟩

end Teichmuller.Gardiner
end
