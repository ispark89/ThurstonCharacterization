/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.SimpleCurves
public import Foundations.TeichmullerSpaces.ModelBasics

@[expose] public section
open Surface Surface.Curves
/-! # Parametrized simple curves and free homotopy on marked surfaces -/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace HyperbolicSurface.Representatives
open Collar
variable {S : Type} [TopologicalSpace S] {P : Set S} {f g h : ℝ → S}

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
  [OrientedSurface S] {x : TeichmullerSpace S P}

attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic

def curve (A : GeodesicModel x) (g : ClosedGeodesic A.cover) (t : ℝ) :=
  A.coord (g.path (g.length * t))

theorem curve_simple (A : GeodesicModel x) (g : ClosedGeodesic A.cover) (hg : g.Simple) :
    Simple (curve A g) := by
  refine ⟨?_,?_,?_⟩
  · have c : Continuous g.path := A.cover.covering.continuous.comp
      (g.liftLine.continuous.subtype_mk g.liftLine.upper)
    exact continuous_subtypeVal.comp (A.mark.continuous.comp
      (c.comp (continuous_const.mul continuous_id)))
  · intro t
    unfold curve
    rw [mul_add,mul_one]
    exact congrArg A.coord (g.periodic _)
  · intro s t h
    have eq := (Subtype.val_injective.comp A.mark.injective)
      (show A.coord (g.path (g.length*s)) = A.coord (g.path (g.length*t)) from h)
    have per : Periodic g.path g.length := g.periodic
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico g.pos (g.length*s) 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico g.pos (g.length*t) 0
    rw [zero_add] at hm hn
    have e := hg hm hn ((per.sub_zsmul_eq m).trans (eq.trans (per.sub_zsmul_eq n).symm))
    refine ⟨m-n,mul_left_cancel₀ g.pos.ne' ?_⟩
    rw [Int.cast_sub]
    simp only [zsmul_eq_mul] at e
    linear_combination e

theorem curve_range (A : GeodesicModel x) (g : ClosedGeodesic A.cover) :
    range (curve A g) = A.curve g := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨g.length*t,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨s / g.length,by rw [curve,mul_div_cancel₀ _ g.pos.ne']⟩

theorem curve_avoid (A : GeodesicModel x) (g : ClosedGeodesic A.cover) (t : ℝ) :
    curve A g t ∉ P := (A.mark _).property

theorem class_iff {Q : Set S} {y : TeichmullerSpace S Q}
    (A : GeodesicModel x) (B : GeodesicModel y) {j : B.X → A.X}
    (mark : ∀ z, A.coord (j z) = B.coord z)
    (g : ClosedGeodesic A.cover) (h : ClosedGeodesic B.cover) :
    ClassImage j g h ↔ Free P (curve A g) (curve B h) := by
  constructor
  · rintro ⟨ε,sign,H,loop,start,last⟩
    have cont : Continuous A.coord := continuous_subtypeVal.comp A.mark.continuous
    refine ⟨ε,sign,⟨A.coord ∘ H,cont.comp H.continuous⟩,fun _ => (A.mark _).property,
      fun t => congrArg A.coord (loop t),fun s => congrArg A.coord (start s),?_⟩
    intro s
    change A.coord (H (1,s)) = B.coord (h.path (h.length * (ε * (s:ℝ))))
    rw [last,mark,mul_comm ε h.length,mul_assoc]
  · rintro ⟨ε,sign,H,av,loop,start,last⟩
    let L : ContinuousMap (I × I) A.X :=
      ⟨fun z => A.mark.symm ⟨H z,av z⟩,A.mark.symm.continuous.comp (H.continuous.subtype_mk _)⟩
    have inj : Injective A.coord := Subtype.val_injective.comp A.mark.injective
    have e (z) : A.coord (L z) = H z := congrArg Subtype.val (A.mark.apply_symm_apply _)
    refine ⟨ε,sign,L,fun t => inj ((e _).trans ((loop t).trans (e _).symm)),
      fun s => inj ((e _).trans (start s)),?_⟩
    intro s
    apply inj
    rw [e,last,mark,mul_comm ε h.length,mul_assoc]
    rfl

theorem to_iso (A : GeodesicModel x) (g : ClosedGeodesic A.cover) (_hg : g.Simple)
    {f : ℝ → S} (hf : Simple f) (he : EssentialCurve P (range f))
    (h : Free P (curve A g) f) : CurveIsotopic P (A.curve g) (range f) := by
  obtain ⟨k,hk,iso⟩ := A.straightens _ he
  have free := of_iso hf (curve_simple A k hk)
    (fun t => Set.disjoint_left.mp he.2.1 (mem_range_self t))
    (by rw [curve_range]; exact iso)
  have img := (class_iff A A (j := id) (fun _ => rfl) g k).mpr
    (h.trans free hf.period (curve_simple A k hk).period)
  have tr := External.geodesic_unique inferInstance inferInstance g k img
  change CurveIsotopic P (range f) (A.curve k) at iso
  rw [GeodesicModel.curve,tr]
  exact iso.symm

end HyperbolicSurface.Representatives
end
