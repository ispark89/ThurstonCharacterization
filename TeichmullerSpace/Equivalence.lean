/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Compare
public import TeichmullerSpace.TransportWeights

@[expose] public section
/-! # Transport of a Thurston map and its rational realizations -/
open Surface Set Filter Topology
namespace Thurston
open Sphere
open scoped Thurston.Sphere

variable {S T U : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
  [ChartedSpace Plane S] [ChartedSpace Plane T] [ChartedSpace Plane U]
  {F : ThurstonMap S} {G : ThurstonMap T} {H : ThurstonMap U}

namespace ThurstonEquiv
variable (D : ThurstonEquiv F G)

theorem marks : D.a '' F.P = G.P :=
  (F.weights_invariant G D.a D.b D.agree D.square D.localDegree).1

theorem marks_b : D.b '' F.P = G.P :=
  (Set.image_congr D.agree).symm.trans D.marks

theorem weight (x : S) : G.weight (D.a x) = F.weight x :=
  (F.weights_invariant G D.a D.b D.agree D.square D.localDegree).2.1 x

include D in
theorem orbifoldEuler : G.orbifoldEuler = F.orbifoldEuler :=
  (F.weights_invariant G D.a D.b D.agree D.square D.localDegree).2.2

include D in
theorem hyperbolic : F.HyperbolicOrbifold ↔ G.HyperbolicOrbifold := by
  unfold ThurstonMap.HyperbolicOrbifold
  rw [D.orbifoldEuler]

theorem on_marks {x : S} (hx : x ∈ F.P) : G.f (D.a x) = D.a (F.f x) := by
  rw [D.agree hx, D.square]

/-- Invert the equivalence without needing an isotopy of pointwise inverses. -/
def symm : ThurstonEquiv G F where
  a := D.a.symm
  b := D.b.symm
  posA := D.posA.symm
  posB := D.posB.symm
  iso := D.iso.inverse_marking D.marks
  square z := by
    apply D.a.injective
    rw [D.a.apply_symm_apply, ← D.square, D.b.apply_symm_apply]

def trans (E : ThurstonEquiv G H) : ThurstonEquiv F H where
  a := D.a.trans E.a
  b := D.b.trans E.b
  posA := D.posA.trans E.posA
  posB := D.posB.trans E.posB
  iso := by
    have sub : MapsTo D.b F.P G.P := by rw [← D.marks_b]; exact mapsTo_image _ _
    exact (E.iso.precomposeHomeo D.b sub).trans (D.iso.postcomp E.a)
  square x := (E.square (D.b x)).trans (congrArg E.a (D.square x))

def refl (F : ThurstonMap S) [T2Space S] [SecondCountableTopology S] [OrientedSurface S] :
    ThurstonEquiv F F := by
  have h : Positive (Homeomorph.refl S) := by
    intro a ha b hb x ax bx
    have hm : a x ∈ (a.symm.trans b).source :=
      ⟨a.map_source ax, show a.symm (a x) ∈ b.source by rwa [a.left_inv ax]⟩
    have hs := (orientation_iff _).mp (OrientedSurface.compatible a ha b hb) (a x) hm
    refine (hs.chart a ax rfl).congr .rfl ?_
    filter_upwards [a.open_source.mem_nhds ax] with z hz
    exact congrArg (toC ∘ b) (a.left_inv hz)
  exact ⟨Homeomorph.refl _, Homeomorph.refl _, h, h,
    ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => (Homeomorph.refl _).isHomeomorph⟩, fun _ => rfl⟩

include D in
theorem pull_realization {R : Y → Y} (h : Realizes G R) : Realizes F R := by
  obtain ⟨a, b, ha, hb, r, iso, sq⟩ := h
  have sub : MapsTo D.b F.P G.P := by rw [← D.marks_b]; exact mapsTo_image _ _
  exact ⟨D.a.trans a, D.b.trans b, (D.posA.trans (.of_marking ha)).marking,
    (D.posB.trans (.of_marking hb)).marking, r,
    (iso.precomposeHomeo D.b sub).trans (D.iso.postcomp a),
    fun x => (sq (D.b x)).trans (congrArg a (D.square x))⟩

include D in
theorem realizes_iff (R : Y → Y) : Realizes F R ↔ Realizes G R :=
  ⟨D.symm.pull_realization, D.pull_realization⟩

include D in
theorem rational_iff : RationalRealization F ↔ RationalRealization G :=
  exists_congr D.realizes_iff

end ThurstonEquiv

/-- A commuting square with positive isotopic homeomorphisms automatically
equips the target self-map with the full Thurston map structure. -/
theorem ThurstonMap.transport (F : ThurstonMap S) {a b : S ≃ₜ T} {g : T → T}
    (ha : Positive a) (hb : Positive b)
    (hi : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (sq : ∀ x, g (b x) = a (F.f x)) :
    ∃ G : ThurstonMap T, G.f = g ∧ Nonempty (ThurstonEquiv F G) := by
  have sphere : Nonempty (T ≃ₜ Y) := ⟨a.symm.trans F.sphere.some⟩
  have inv (y : T) : F.f (b.symm y) = a.symm (g y) := by
    apply a.injective
    rw [a.apply_symm_apply, ← sq, b.apply_symm_apply]
  let d := F.localDegree ∘ b.symm
  have model (y : T) : PowerModel g y (d y) :=
    PowerModel.change_coordinates ha.symm hb.symm inv (F.model _)
  have finite (y : T) : (g ⁻¹' {y}).Finite := by
    apply ((F.fiber_finite (a.symm y)).image b).subset
    intro z hz
    exact ⟨b.symm z, (inv z).trans (congrArg a.symm (show g z = y from hz)), b.apply_symm_apply z⟩
  have pc : (postcritical g d).Finite := by
    have h : Set.MapsTo g (a '' F.P) (a '' F.P) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← eqOn_of_isotopic hi hx, sq]
      exact mem_image_of_mem _ (F.mapsTo_P hx)
    apply ((show F.P.Finite from F.pcf).image a).subset
    rintro _ ⟨x, hx, n, rfl⟩
    rw [Function.iterate_succ_apply]
    apply h.iterate n
    exact ⟨F.f (b.symm x), criticalValue_mem hx, (congrArg a (inv x)).trans (a.apply_symm_apply _)⟩
  have deg (y : T) : ∑ z ∈ (finite y).toFinset, d z = F.degree := by
    rw [← F.degree_formula (a.symm y)]
    apply Finset.sum_bij (fun z _ => b.symm z)
    · intro z hz
      rw [Set.Finite.mem_toFinset] at hz ⊢
      exact (inv z).trans (congrArg a.symm (show g z = y from hz))
    · exact fun _ _ _ _ e => b.symm.injective e
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      exact ⟨b x, (finite y).mem_toFinset.mpr ((sq x).trans
        ((congrArg a (show F.f x = a.symm y from hx)).trans (a.apply_symm_apply y))), b.symm_apply_apply _⟩
    · exact fun _ _ => rfl
  let G : ThurstonMap T :=
    ⟨sphere, g, PowerModel.continuous model, d, model, F.degree, F.degree_ge_two, finite, deg, pc⟩
  exact ⟨G, rfl, ⟨a, b, ha, hb, hi, sq⟩⟩

/-- Every realization really is a postcritically finite Thurston map on
the standard sphere. The equivalence transports the entire orbifold. -/
theorem Realizes.asThurstonMap {R : Y → Y} (h : Realizes F R) :
    ∃ G : ThurstonMap Y, G.f = R ∧ Nonempty (ThurstonEquiv F G) := by
  obtain ⟨a, b, ha, hb, _, hi, sq⟩ := h
  exact F.transport (.of_marking ha) (.of_marking hb) hi sq

end Thurston
