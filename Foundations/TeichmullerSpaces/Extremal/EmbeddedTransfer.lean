/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.ExtremalCriterion
public import Foundations.HyperbolicSurfaces.FTGeodesics
public import Foundations.TeichmullerSpaces.LoopMove

@[expose] public section
open Surface Surface.FiniteType
/-! # Transfer of embedded cylinders in a marking class

The two strip parametrizations need not have the same central circle.
Translation equivariance supplies a free homotopy, which can be converted
to an ambient isotopy via a simple geodesic when the Euler characteristic
is negative. No extremal mapping or distance theorem enters the argument.
-/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Teichmuller.Extremal
open Collar Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- Only the passage from a free homotopy to an ambient isotopy of
essential simple loops needs to be supplied for the strip argument. -/
def CoreIsotopy (P : Set S) : Prop :=
  ∀ {C : Set S}, Essential P C → ∀ {f g : ℝ → S}, Simple f → Simple g →
    CurveIsotopic P C (range f) → Free P f g → CurveIsotopic P C (range g)

theorem core_isotopy_negative [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Negative S P)
    (M : MarkedRiemannSurface S P) : CoreIsotopy P := by
  obtain ⟨A,hA⟩ := External.finite_uniformization fin neg M
  intro C hc f g sf sg iso free
  obtain ⟨r,hr,ir⟩ := A.straightens _ hc
  have first := of_iso (A.simple r hr) sf (fun _ => A.avoid _)
    (by rw [A.route_range]; exact ir.symm.trans iso)
  exact ir.trans (A.isotopic_of_free fin hA r hr sg (first.trans free sf.period sg.period))

/-- Even for a map satisfying the unit ring bound the conclusion holds
with every strictly larger constant. This avoids assuming that a ring
map of distortion one has already been shown conformal. -/
theorem height_transfer_of_isotopy (top : CoreIsotopy P)
    (M N : MarkedRiemannSurface S P) : HeightTransfer M N := by
  let := M.topology
  let := M.charted
  let := M.hausdorff
  let := M.secondCountable
  let := M.analytic
  let := N.topology
  let := N.charted
  let := N.hausdorff
  let := N.secondCountable
  let := N.analytic
  intro K g qc iso J gt C hc h test
  let d := (M.f.trans g).trans N.f.symm
  have rel : SurfaceIsotopicRel d.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
    have s := iso.postcomp N.f.symm
    rwa [show N.f.symm.toContinuousMap.comp N.f.toContinuousMap =
      (Homeomorph.refl S).toContinuousMap from by ext; exact N.f.symm_apply_apply _] at s
  obtain ⟨ph,u,du,av,per,inj,core,emb⟩ := test
  obtain ⟨k,pk,bd,_,φ,cφ,bφ,pφ,hol⟩ :=
    uniformize (qc.1.trans_lt gt) g (qc.mono gt.le) ph u du per
  let w := M.f.symm ∘ u
  have cw : ContinuousOn w (strip h) := M.f.symm.continuous.comp_continuousOn du.continuousOn
  have safe (z) (hz : z ∈ strip h) : w z ∉ P := by
    intro hit
    exact av z hz ⟨_,hit,M.f.apply_symm_apply _⟩
  have pw (z) (hz : z ∈ strip h) : w (z+1) = w z := congrArg M.f.symm (per z hz)
  have move := move_end rel (strip_move ph pk cw safe pw cφ bφ.mapsTo pφ)
  have endpt (z : ℂ) : d (w z) = N.f.symm (g (u z)) := by simp [d,w]
  have mapped (z : ℂ) (hz : z ∈ strip k) (t : ℂ) (ht : t ∈ strip k)
      (e : g (u (φ z)) = g (u (φ t))) : ∃ n : ℤ, z = t + n := by
    obtain ⟨n,en⟩ := emb rfl _ (bφ.mapsTo hz) _ (bφ.mapsTo ht) (g.injective e)
    have hit : t + (n:ℂ) ∈ strip k := by simpa [strip] using ht
    exact ⟨n,bφ.injOn hz hit (en.trans (all_translations pφ t ht n).symm)⟩
  have simple (x y : ℝ) (e : g (u (φ x)) = g (u (φ y))) : ∃ n : ℤ, x = y + n := by
    obtain ⟨n,en⟩ := mapped _ (Strip.real pk x) _ (Strip.real pk y) e
    exact ⟨n,Complex.ofReal_injective (by push_cast; exact en)⟩
  have period (z : ℂ) (hz : z ∈ strip k) : g (u (φ (z+1))) = g (u (φ z)) := by
    rw [pφ _ hz,per _ (bφ.mapsTo hz)]
  refine ⟨k,⟨pk,g ∘ u ∘ φ,hol,?_,period,simple,?_,fun _ => mapped⟩,bd⟩
  · rintro z hz ⟨p,hp,e⟩
    have fix : d '' P = P := rel.image_marking (by simp)
    have m : d (w (φ z)) ∈ P := by rw [endpt,← (show N.f p = g (u (φ z)) from e),
      Homeomorph.symm_apply_apply]; exact hp
    exact safe _ (bφ.mapsTo hz) (d.injective.mem_set_image.mp (fix.symm.subset m))
  · apply top hc _ _ core
    · apply free_iff.mpr
      left
      simpa only [Function.comp_def,endpt] using! move
    · exact ⟨cw.comp_continuous Complex.continuous_ofReal (Strip.real ph),
        fun x => by rw [Complex.ofReal_add,Complex.ofReal_one]; exact pw _ (Strip.real ph x),
        fun x y eq => inj x y (M.f.symm.injective eq)⟩
    · exact ⟨N.f.symm.continuous.comp (hol.continuousOn.comp_continuous Complex.continuous_ofReal
        (Strip.real pk)),fun x => by rw [Complex.ofReal_add,Complex.ofReal_one]
                                     exact congrArg N.f.symm (period _ (Strip.real pk x)),
        fun x y eq => simple x y (N.f.symm.injective eq)⟩

theorem height_transfer_negative [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Negative S P)
    (M N : MarkedRiemannSurface S P) : HeightTransfer M N :=
  height_transfer_of_isotopy (core_isotopy_negative fin neg M) M N

end Teichmuller.Extremal
end
