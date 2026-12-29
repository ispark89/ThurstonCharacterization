/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAtlas
public import Foundations.SurfaceTopology.Epstein.EpsteinUniversal

/-!
# Simple connectivity under cutting and capping

A map out of the capped space extends over the original band by joining
the values at the two caps. Lift on the original simply connected surface.
The lifted map is constant on each boundary circle, hence descends through
the quotient. Applying this to a retraction to a clopen component gives
a section of its universal covering.
-/
@[expose] public section
open Set Function Surface Topology
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    [SimplyConnectedSpace S] (D : Cut S)

/-- Any map from the capped space to a path connected space lifts to any
surjective covering of that space. -/
theorem lift_caps {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    [PathConnectedSpace Y] {p : E → Y} (cov : IsCoveringMap p) (onto : Surjective p)
    (r : C(D.caps.Space,Y)) :
    ∃ G : C(D.caps.Space,E), p ∘ G = r := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  let w := PathConnectedSpace.somePath (r (D.cap false)) (r (D.cap true))
  let q : C(D.extSet,D.caps.Space) := ⟨D.caps.q,continuous_quotient_mk'⟩
  obtain ⟨F,keep,_⟩ := D.glue (r.comp q) w.toContinuousMap
    (fun z => (congrArg r (D.cap_eq false z)).trans w.source.symm)
    (fun z => (congrArg r (D.cap_eq true z)).trans w.target.symm)
  let a := Classical.arbitrary S
  obtain ⟨e,he⟩ := onto (F a)
  obtain ⟨L,⟨_,lift⟩,_⟩ := cov.existsUnique_continuousMap_lifts F a e he
  let g : C(D.extSet,E) := ⟨L ∘ Subtype.val,L.continuous.comp continuous_subtypeVal⟩
  have lg (b : D.extSet) : p (g b) = r (D.caps.q b) := (congrFun lift b.val).trans (keep b)
  have edge_eq (i : Bool) (z : Circle) : p (g (D.edge i z)) = r (D.cap i) :=
    (lg _).trans (congrArg r (D.cap_eq i z))
  have constant (i : Bool) (z w : Circle) : g (D.edge i z) = g (D.edge i w) :=
    cov.const_of_comp (g.continuous.comp (D.edge_cont i))
      (fun a b => (edge_eq i a).trans (edge_eq i b).symm) z w
  have fac : FactorsThrough g q := by
    intro b c eq
    rcases (D.caps.eq b c).mp eq with rfl|⟨⟨z,rfl⟩,⟨t,rfl⟩⟩|⟨⟨z,rfl⟩,⟨t,rfl⟩⟩
    · rfl
    · exact constant false z t
    · exact constant true z t
  have qm : IsQuotientMap q := isQuotientMap_quotient_mk' (s:=D.caps.rel)
  refine ⟨qm.lift g fac,funext fun y => ?_⟩
  obtain ⟨b,rfl⟩ := qm.surjective y
  have eq : qm.lift g fac (q b) = g b := DFunLike.congr_fun (qm.lift_comp g fac) b
  exact (congrArg p eq).trans (lg b)

/-- Every capped component of a simply connected surface is simply connected.
No orientation or compactness assumption is needed. -/
theorem simply_connected_component (x : D.caps.Space) :
    SimplyConnectedSpace (pathComponent x) := by
  classical
  let Y := pathComponent x
  have op : IsClopen Y := D.clopen_component x
  have : T2Space D.caps.Space := D.caps.hausdorff
  have : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.mp
    isPathConnected_pathComponent
  let : ChartedSpace Plane Y := D.componentChartedSpace x
  obtain ⟨E,top,t2,sc,atlas,p,cov,onto⟩ := exists_universal Y
  let k (y : D.caps.Space) := if y ∈ Y then y else x
  have ck : Continuous k := Continuous.if
    (by rw [show {y | y ∈ Y} = Y from rfl,op.frontier_eq]; simp) continuous_id continuous_const
  have km (y) : k y ∈ Y := by
    unfold k
    split
    · assumption
    · exact mem_pathComponent_self x
  let r : C(D.caps.Space,Y) := ⟨fun y => ⟨k y,km y⟩,ck.subtype_mk _⟩
  obtain ⟨G,lift⟩ := D.lift_caps cov onto r
  let s : C(Y,E) := ⟨G ∘ Subtype.val,G.continuous.comp continuous_subtypeVal⟩
  have left (y : Y) : p (s y) = y :=
    (congrFun lift y.val).trans (Subtype.ext (ite_eq_left y.property))
  let y₀ : Y := ⟨x,mem_pathComponent_self x⟩
  have right : s ∘ p = id :=
    cov.eq_of_comp_eq (s.continuous.comp cov.continuous) continuous_id
      (funext fun z => left (p z)) (s y₀) (congrArg s (left y₀))
  let h : Y ≃ₜ E := {
    toFun := s
    invFun := p
    left_inv := left
    right_inv := fun z => congrFun right z
    continuous_toFun := s.continuous
    continuous_invFun := cov.continuous }
  exact h.toHomotopyEquiv.simplyConnectedSpace

end Surface.Epstein.Cut
end
open Surface.Epstein
#print axioms Cut.lift_caps
#print axioms Cut.simply_connected_component
