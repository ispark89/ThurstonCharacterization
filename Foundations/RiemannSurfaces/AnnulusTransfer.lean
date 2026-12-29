/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.LoopMove
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticTrace

@[expose] public section
/-! # Transferring a marked loop cylinder across a quasiconformal map

Straight segments in the strip give a free homotopy from the original
core to that of a new parametrization. In the target the isotopy of
markings must be applied to the whole homotopy, including the moving
basepoint of the loop. No simplicity assumption is needed.
-/
open Surface Thurston Thurston.Sphere Set Function
open scoped Manifold Thurston.Sphere unitInterval
noncomputable section
namespace Surface
open SphereQuadratic Collar

variable {S : Type} [TopologicalSpace S] {P : Set S}

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
  [ChartedSpace Plane S] [OrientedSurface S]

/-- Transfer a test annulus directly between the two marked surfaces. -/
theorem _root_.Surface.FiniteType.annulus_transfer [CompactSpace S] (fin : P.Finite) (ft : Surface.HasFiniteType S)
    (γ : ContinuousMap unitInterval S)
    (x y : TeichmullerSpace S P) (K : ℝ)
    (dil : Real.exp (2 * Surface.FiniteType.distance x y) ≤ K) :
    ∀ h ∈ loopHeights x γ, ∃ k ∈ loopHeights y γ, h ≤ K * k := by
  let := Surface.FiniteType.metric fin ft
  by_cases gt : 1 < K
  case neg =>
    rw [← Surface.FiniteType.metric_dist fin ft] at dil
    have le := le_of_not_gt gt
    have nn : 0 ≤ 2 * dist x y := by positivity
    have one := Real.one_le_exp_iff.mpr nn
    have eq := Real.exp_le_one_iff.mp (dil.trans le)
    have hk := le_antisymm le (one.trans dil)
    have e : x = y := dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
    subst y
    exact fun h hh => ⟨h,hh,by rw [hk,one_mul]⟩
  rintro h ⟨M,rfl,test⟩
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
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
  obtain ⟨g,qc,_,iso⟩ := (External.teich_extremal fin ft M N K).2 dil
  let d := (M.f.trans g).trans N.f.symm
  have rel : SurfaceIsotopicRel d.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
    have s := iso.postcomp N.f.symm
    rwa [show N.f.symm.toContinuousMap.comp N.f.toContinuousMap =
      (Homeomorph.refl S).toContinuousMap from by ext; exact N.f.symm_apply_apply _] at s
  obtain ⟨ph,u,du,av,per,H,avoid,loop,first,last⟩ := test
  obtain ⟨k,pk,bd,φ,cφ,mφ,pφ,hol⟩ : ∃ k : ℝ, 0 < k ∧ h ≤ K * k ∧
      ∃ φ : ℂ → ℂ, ContinuousOn φ (strip k) ∧ MapsTo φ (strip k) (strip h) ∧
        (∀ z ∈ strip k, φ (z + 1) = φ z + 1) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u ∘ φ) (strip k) := by
    by_cases good : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ u) (strip h)
    · exact ⟨h,ph,le_mul_of_one_le_left ph.le gt.le,id,continuousOn_id,mapsTo_id _,
        fun _ _ => rfl,good⟩
    obtain ⟨k,pk,bd,_,φ,c,b,s,t⟩ := External.qc_cylinder_uniformization g qc ph u du per gt good
    exact ⟨k,pk,bd,φ,c,b.mapsTo,s,t⟩
  let w : ℂ → S := d ∘ M.f.symm ∘ u
  have cw : ContinuousOn w (strip h) :=
    d.continuous.comp_continuousOn (M.f.symm.continuous.comp_continuousOn du.continuousOn)
  have safe (z) (hz : z ∈ strip h) : w z ∉ P := by
    have fix : d '' P = P := rel.image_marking (by simp)
    intro hit
    have mem : M.f.symm (u z) ∈ P := d.injective.mem_set_image.mp (fix.symm.subset hit)
    exact av z hz ⟨_,mem,M.f.apply_symm_apply _⟩
  have pw (z) (hz : z ∈ strip h) : w (z+1) = w z := congrArg (d ∘ M.f.symm) (per z hz)
  let f (s : ℝ) : S := H (0,Set.projIcc 0 1 zero_le_one s)
  have start : Surface.Curves.Move P f (fun s : ℝ => M.f.symm (u s)) := by
    refine ⟨H,avoid,loop,?_,fun s => M.f.eq_symm_apply.mpr (last s)⟩
    intro s
    simp [f]
  have move : Surface.Curves.Move P f (fun s : ℝ => w (φ s)) :=
    (Surface.Curves.move_end rel start).trans (Surface.Curves.strip_move ph pk cw safe pw cφ mφ pφ)
  obtain ⟨L,nl,pl,fl,ll⟩ := move
  have endpt (z : ℂ) : N.f (w z) = g (u z) := by simp [w,d]
  refine ⟨k,⟨N,rfl,pk,g ∘ u ∘ φ,hol,?_,?_,L,nl,pl,?_,?_⟩,bd⟩
  · rintro z hz ⟨p,hp,equality⟩
    have ep : p = w (φ z) := N.f.injective (equality.trans (endpt _).symm)
    exact safe _ (mφ hz) (ep ▸ hp)
  · intro z hz
    change g (u (φ (z+1))) = g (u (φ z))
    rw [pφ z hz,per _ (mφ hz)]
  · intro s
    rw [fl]
    simpa [f] using first s
  · intro s
    rw [ll]
    exact endpt _

end Surface
end
