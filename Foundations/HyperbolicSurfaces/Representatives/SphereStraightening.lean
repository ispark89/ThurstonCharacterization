/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.FixedTarget
public import Foundations.SurfaceTopology.Bigon.CapDetour
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicReturn
public import Foundations.SurfaceTopology.Bigon.InnermostCap

@[expose] public section
open Surface.Bigon Teichmuller.Extremal Surface Surface.Curves
/-! # Geodesic straightening on a finitely punctured sphere

Minimize transverse intersections with the primitive simple geodesic
held fixed. A nontrivial minimum yields a returning lift and then an
innermost unmarked cap. Removing that cap contradicts minimality.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped Manifold ContDiff OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace HyperbolicSurface.Representatives

attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

variable {S : Type} [TopologicalSpace S] {P : Set S}

/-- The simple geodesic in the free homotopy class of an essential
sphere curve represents its ambient isotopy class relative to the marks. -/
theorem sphere_straightens
    (sphere : S ≃ₜ OnePoint ℂ) (fin : P.Finite) (A : UniformizedSurface P)
    (D : Collar.Cover A.X) (C : Set S) (hc : Surface.FiniteType.Essential P C) :
    ∃ g : Collar.ClosedGeodesic D, g.Simple ∧
      CurveIsotopic P C ((fun z => (A.mark z).val) '' g.trace) := by
  let B : UniformizedSurface (sphere '' P) :=
    { X := A.X
      mark := A.mark.trans (sphere.subtype fun _ => not_congr sphere.injective.mem_set_image.symm) }
  have fin' := fin.image sphere
  have he := ((Surface.FiniteType.essential_sphere ⟨sphere⟩).mp hc).image sphere rfl
  let e := he.1.some.symm
  have sf := walk_simple e
  have rf := walk_range e
  have ef : EssentialCurve (sphere '' P) (range (walk e)) := rf.symm ▸ he
  obtain ⟨g,sg,mv⟩ := sphere_simple_geodesic (Homeomorph.refl _) fin' sf ef B D
  obtain ⟨sl,rl⟩ := Collar.Cuts.simple_route g sg
  let j (z : B.X) := (B.mark z).val
  have cj : Continuous j := continuous_subtypeVal.comp B.mark.continuous
  have ji : Injective j := Subtype.val_injective.comp B.mark.injective
  let k : ℝ → Y := j ∘ Collar.Cuts.route g
  have sk : Simple k := ⟨cj.comp sl.cont,sl.period.comp j,
    fun s t eq => sl.inj s t (ji eq)⟩
  have rk : range k = j '' g.trace := (range_comp _ _).trans (congrArg (j '' ·) rl)
  have free : Free (sphere '' P) (walk e) k := free_iff.mpr (Or.inl mv)
  refine ⟨g,sg,(CurveIsotopic.image_iff sphere rfl).mp ?_⟩
  rw [Set.image_image]
  change CurveIsotopic (sphere '' P) (sphere '' C) (j '' g.trace)
  rw [← rf,← rk]
  rcases free.fixed_target_reduction sf sk fin' ef with iso|⟨u,_,red,move⟩
  · exact iso
  have finite := red.cross.finite red.first.compact_range sk.compact_range
  have hit : (range u ∩ range k).Nonempty :=
    (ncard_pos finite).mp (lt_trans (by decide : 0 < 2) red.many)
  obtain ⟨α,p,U,V,ca,ia,sub,l,r,hp,inside,cut,clear⟩ :=
    geodesic_return_cap fin' B g sg red.first move (range k) rk red.cross hit
  obtain ⟨β,X,Z,cb,ib,sb,b0,b1,mid,cut',av,_,eq,_⟩ :=
    innermost_cap red.first sk.circle red.cross ca ia sub l r hp inside cut clear
  obtain ⟨E,a,c,strict⟩ :=
    empty_cap_decrease fin' red.first red.essential sk.circle red.cross red.many hp
      cb ib sb b0 b1 mid cut' av eq
  exact ((ncard_lt_ncard strict finite).not_ge (red.minimal E a c)).elim

end HyperbolicSurface.Representatives
end

