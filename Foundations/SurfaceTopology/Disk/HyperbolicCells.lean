/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.KleinCells
public import Foundations.SurfaceTopology.Disk.MarkedSphereCells

@[expose] public section
open Set Function Metric Topology Filter Surface Surface.Collar Surface.Collar.Polar
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate
noncomputable section
namespace Surface.Disk

/-- The two existing upper-half-plane types carry the same topology. -/
def halfPlaneHomeomorph : ℍ ≃ₜ ↥halfPlane where
  toFun z := ⟨z.coe,z.coe_im_pos⟩
  invFun z := ⟨z.val,z.property⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl
  continuous_toFun := UpperHalfPlane.continuous_coe.subtype_mk _
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr continuous_subtypeVal

/-- Mathlib's metric has curvature -1, while the existing collar metric
has curvature -4. Their distances differ by a factor of two. -/
theorem upperHalfPlane_dist (z w : ℍ) :
    dist z w = 2 * planeDist z.coe w.coe := by
  rw [UpperHalfPlane.dist_eq,planeDist,dist_eq_norm]
  rfl

/-- Reuse the isometries constructed in the project by comparing
universal covers (via Schwarz's lemma). -/
def changeBaseHomeomorph (u v : ℍ) {r : ℂ} (hr : Complex.normSq r = 1) : ℍ ≃ₜ ℍ where
  toFun z := ⟨changeBase u.coe v.coe r z.coe,changeBase_on u.im_pos v.im_pos hr z.coe_im_pos⟩
  invFun z := ⟨changeBase v.coe u.coe (conj r) z.coe,
    changeBase_on v.im_pos u.im_pos (by simpa using hr) z.coe_im_pos⟩
  left_inv z := UpperHalfPlane.ext (changeBase_inv u.im_pos v.im_pos hr z.coe_im_pos)
  right_inv z := UpperHalfPlane.ext (by
    have e := changeBase_inv v.im_pos u.im_pos (r := conj r)
      (by simpa using hr) z.coe_im_pos
    simpa using e)
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    ((changeBase_diff u.im_pos hr).continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z => z.coe_im_pos))
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    ((changeBase_diff v.im_pos (by simpa using hr : Complex.normSq (conj r) = 1)).continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe (fun z => z.coe_im_pos))

theorem changeBaseHomeomorph_isometry (u v : ℍ) {r : ℂ} (hr : Complex.normSq r = 1) :
    Isometry (changeBaseHomeomorph u v hr) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [upperHalfPlane_dist,upperHalfPlane_dist]
  exact congrArg (fun d : ℝ => 2*d) (changeBase_dist u.im_pos v.im_pos hr z.coe_im_pos w.coe_im_pos)

theorem changeBaseHomeomorph_center (u v : ℍ) {r : ℂ} (hr : Complex.normSq r = 1) :
    changeBaseHomeomorph u v hr u = v := by
  apply UpperHalfPlane.ext
  change changeBase u.coe v.coe r u.coe = v.coe
  simp [changeBase,cay,uncay]

/-- Every fiber of a holomorphic hyperbolic covering is transitive
under isometric deck homeomorphisms. -/
theorem hyperbolic_cover_deck {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (C : Cover X) :
    IsometricDeckTransitive (fun z : ℍ => C.proj z.coe) := by
  intro u v eq
  have covId : IsCoveringMap (id : X → X) := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    exact (Homeomorph.refl X).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => finite_singleton x) (Homeomorph.refl X).isLocalHomeomorph.isLocalHomeomorphOn
  obtain ⟨r,hr,h⟩ := LiftLines.identify (C := C) (D := C) covId mdifferentiable_id
    v.coe_im_pos u.coe_im_pos eq.symm
  exact ⟨changeBaseHomeomorph u v hr,changeBaseHomeomorph_isometry u v hr,
    changeBaseHomeomorph_center u v hr,fun z => h z.coe z.coe_im_pos⟩

/-- Finite closed disk decomposition and finite projected bisectors for
a compact holomorphic hyperbolic quotient. The quotient may be pulled
back along any homeomorphism of the target. -/
theorem hyperbolic_marked_cell_decomposition {X S : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (C : Cover X) (e : X ≃ₜ S) {P : Set S} (fin : P.Finite) :
    let T : ℍ → S := fun z => e (C.proj z.coe)
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∃ K : Set S, ∀ i, ∃ (a : ℍ) (N : Set ℍ), a ∈ T ⁻¹' K ∧ N.Finite ∧ N ⊆ (T ⁻¹' K) \ {a} ∧
        (D i).A = T '' metricVoronoi (T ⁻¹' K) a ∧
        IsCompact (metricVoronoi (T ⁻¹' K) a) ∧ InjOn T (metricVoronoi (T ⁻¹' K) a) ∧
        frontier (D i).A = ⋃ b ∈ N, T '' {z ∈ metricVoronoi (T ⁻¹' K) a | dist z a = dist z b} := by
  dsimp only
  let T : ℍ → S := fun z => e (C.proj z.coe)
  have cov : IsCoveringMap T := (C.covering.comp_homeomorph halfPlaneHomeomorph).homeomorph_comp e
  have onto : Surjective T := by
    intro x
    obtain ⟨z,hz,h⟩ := C.onto (e.symm x)
    exact ⟨⟨z,hz⟩,(congrArg e h).trans (e.apply_symm_apply _)⟩
  have deck : IsometricDeckTransitive T := by
    intro u v h
    obtain ⟨k,ki,kv,dk⟩ := hyperbolic_cover_deck C u v (e.injective h)
    exact ⟨k,ki,kv,fun z => congrArg e (dk z)⟩
  exact metric_marked_cell_decomposition cov onto deck
    (klein_projected_voronoi_cell cov.continuous cov.isOpenMap) klein_voronoi_strict fin

end Surface.Disk

namespace Teichmuller.Gardiner
open Surface.Disk Surface.FiniteType Thurston
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- Marked closed disk decomposition for genus at least two, including
punctures as centers. Uniformize the compactification. -/
theorem marked_cell_decomposition_of_hyperbolic_closed (M : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S ∅) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      ∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter := by
  obtain ⟨A,_,⟨C⟩⟩ := External.hyperbolic_uniformization finite_empty neg (M.remark ∅)
  let e : A.X ≃ₜ S := A.mark.trans ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))
  obtain ⟨ι,fi,D,c,overlap,mark,_⟩ := hyperbolic_marked_cell_decomposition C e fin
  exact ⟨ι,fi,D,c,overlap,mark⟩

/-- Every finite-type marked Riemann surface has a finite closed disk
decomposition adapted to the marks, in the precise form needed by the
face-isotopy theorem. This does not yet provide the vertex/edge
straightening of a small homeomorphism. -/
theorem marked_cell_decomposition_of_genus (M : MarkedRiemannSurface S P)
    (fin : P.Finite) {g : ℕ} (genus : HasTopologicalGenus S g) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      ∀ i (y : (D i).A), y.val ∈ P →
        y.val ∈ frontier (D i).A ∨ (D i).e.symm y = diskCenter := by
  rcases g with _|(_|g)
  · obtain ⟨e,_,_⟩ := (Surface.External.spherical_uniformization finite_empty (M.remark ∅))
      ⟨rfl,Or.inr genus⟩
    obtain ⟨D,cover,overlap,marks⟩ := marked_sphere_cell_decomposition fin ⟨M.f.trans e⟩
    exact ⟨Bool,inferInstance,D,cover,overlap,fun i y hy => Or.inl (marks i hy)⟩
  · obtain ⟨ι,fi,D,cover,overlap,marks⟩ := marked_cell_decomposition_of_genus_one M fin genus
    exact ⟨ι,fi,D,cover,overlap,fun i y hy => Or.inr (marks i y hy)⟩
  · have neg : Negative S ∅ := Or.inr ⟨g+2,genus,by unfold IsHyperbolicType; omega⟩
    obtain ⟨ι,fi,D,cover,overlap,marks⟩ := marked_cell_decomposition_of_hyperbolic_closed M fin neg
    exact ⟨ι,fi,D,cover,overlap,fun i y hy => Or.inr (marks i y hy)⟩

end Teichmuller.Gardiner
end
