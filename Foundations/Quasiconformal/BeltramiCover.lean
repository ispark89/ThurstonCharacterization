/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.BeltramiAtlas
public import Foundations.TeichmullerSpaces.PrescribeMarks

@[expose] public section
/-! # Finite pullback and forgetting on the Beltrami quotient

Choose one rational model for the entire coefficient ball. Pullback is
induced by a bounded complex-linear operator. Forgetting is induced by
the identity on the same ball. The commuting square identifies the
descended maps with the actual marked pullback and forgetting maps.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Surface
open Beltrami SphereQuadratic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

namespace Beltrami
variable (F G : ThurstonMap S) (A B : SphereMarking S)

omit [CompactSpace S] in
/-- The identity on the coefficient ball induces the usual forgetful map. -/
theorem forget_projection (sub : F.P ⊆ G.P) (μ : Disk) :
    TeichmullerSpace.forget sub (projection G A μ) = projection F A μ := rfl

variable (marks : G.P = F.f ⁻¹' F.P) {R : Y → Y} (r : RationalOnSphere R)
  (fin : ∀ w, (R ⁻¹' {w}).Finite) (sq : ∀ x, R (B.val x) = A.val (F.f x))

include sq

/-- The relation holds with the full inverse image marked. The first
forget in the statement merely transports along an equality of sets. -/
theorem fullPullback_projection (μ : Disk) :
    TeichmullerSpace.forget marks.subset (F.fullPullback (projection F A μ)) =
      projection G B (pullDisk r fin μ) := by
  let ν := pullDisk r fin μ
  let U := deform A μ
  let V := deform B ν
  have hol := holomorphic_square r fin (μ := μ) (solves μ)
  have full : F.fullPullback (projection F A μ) =
      TeichmullerSpace.mk (V.property.marked (F.f ⁻¹' F.P)) := by
    apply (F.full_graph _ _).mp
    have iso : SurfaceIsotopicRel V.val.toContinuousMap V.val.toContinuousMap
        (F.f ⁻¹' F.P) :=
      ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => V.val.isHomeomorph⟩
    refine ⟨U.property.marked F.P, V.property.marked (F.f ⁻¹' F.P), rfl, rfl,
      V.val, _, iso, hol, ?_⟩
    intro x
    change (solution μ).val (R ((solution ν).val.symm ((solution ν).val (B.val x)))) =
      (solution μ).val (A.val (F.f x))
    rw [Homeomorph.symm_apply_apply, sq]
  rw [full]
  rfl

/-- Well-definedness with respect to marked equivalence, not just
equality almost everywhere. -/
theorem pull_respects (marks : G.P = F.f ⁻¹' F.P) {μ ν : Disk}
    (h : projection F A μ = projection F A ν) :
    projection G B (pullDisk r fin μ) = projection G B (pullDisk r fin ν) := by
  rw [← fullPullback_projection F G A B marks r fin sq, h,
      fullPullback_projection F G A B marks r fin sq]

include marks in
def pullQuotient : Space F A → Space G B :=
  Quotient.map (pullDisk r fin) (fun _ _ => pull_respects F G A B r fin sq marks)

end Beltrami

namespace Beltrami

variable (F G : ThurstonMap S) (A B : SphereMarking S)
  (marks : G.P = F.f ⁻¹' F.P) {R : Y → Y} (r : RationalOnSphere R)
  (fin : ∀ w, (R ⁻¹' {w}).Finite) (sq : ∀ x, R (B.val x) = A.val (F.f x))

/-- Intrinsic check on the quotient. On lifted germs use the operator
R* directly. No differentiability of the projection is required here. -/
theorem pull_plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E} {v : E → Space F A} (h : Plot F A t v) :
    Plot G B t (pullQuotient F G A B marks r fin sq ∘ v) := by
  obtain ⟨m,hm,eq⟩ := h
  exact ⟨_,pull_family r fin hm,eq.fun_comp (pullQuotient F G A B marks r fin sq)⟩

end Beltrami
end Surface
end
