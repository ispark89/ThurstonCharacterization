/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.EmbeddedTransfer
public import Foundations.RiemannSurfaces.Flat.SingleCylinder

@[expose] public section
open Surface Surface.FiniteType
/-! # Embedded cylinder transfer after adding one auxiliary puncture

A slightly narrower source strip leaves a point of the original embedded
annulus outside the entire motion of the core. We add this point for the
isotopy argument and forget it before changing the marking. -/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Teichmuller.Extremal
open Collar Curves

variable {S : Type} [TopologicalSpace S] {P : Set S}

private theorem add_point {C : Set S} (hc : Essential P C) {x : S} (hx : x ∉ C) :
    Essential (insert x P) C := by
  have dis : Disjoint C (insert x P) := by
    rw [disjoint_iff_forall_ne]
    intro a ha b hb h
    subst b
    rcases mem_insert_iff.mp hb with rfl|hp
    · exact hx ha
    · exact disjoint_left.mp hc.2.1 ha hp
  by_cases sph : Nonempty (S ≃ₜ OnePoint ℂ)
  · apply (essential_sphere sph).mpr
    refine ⟨hc.1,dis,?_⟩
    intro y hy
    obtain ⟨a,ha,b,hb,n,i,j⟩ := ((essential_sphere sph).mp hc).2.2 y hy
    exact ⟨a,.inr ha,b,.inr hb,n,i,j⟩
  apply (essential_other sph).mpr
  refine ⟨hc.1,dis,?_⟩
  rintro ⟨p,sh⟩
  apply ((essential_other sph).mp hc).2.2
  refine ⟨p,fun V hv => ?_⟩
  obtain ⟨a,t,m⟩ := sh V hv
  exact ⟨a,t.mono (subset_insert _ _),m⟩

private theorem transfer_core {C : Set S} (hc : Essential P C) {x : S}
    (top : CoreIsotopy (insert x P)) {f g : ℝ → S} (sf : Simple f) (sg : Simple g)
    (core : CurveIsotopic P C (range f)) (hx : x ∉ range f)
    (mv : Move (insert x P) f g) {d : S ≃ₜ S}
    (rel : SurfaceIsotopicRel d.toContinuousMap (Homeomorph.refl S).toContinuousMap P) :
    CurveIsotopic P C (range (d ∘ g)) := by
  have e : Essential P (range f) := by
    obtain ⟨a,t,eq⟩ := core
    have fix : a '' P = P := (t.image_marking rfl).symm.trans (by simp)
    simpa only [eq,fix] using hc.image a
  obtain ⟨u,us,ue⟩ := top (add_point e hx) sf sg (CurveIsotopic.refl _ _)
    (free_iff.mpr (.inl mv))
  have base : CurveIsotopic P (range f) (range g) := ⟨u,us.mono (subset_insert _ _),ue⟩
  have last := CurveIsotopic.change_marking rel (Q := P) (by simp) (range g)
  rw [← range_comp] at last
  exact (core.trans base).trans (by simpa using last.symm)

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
  [ChartedSpace Plane S] [OrientedSurface S]

/-- A strictly larger distortion budget permits narrowing the test strip. -/
theorem height_transfer_aux [CompactSpace S] (_fin : P.Finite)
    (punc : ∀ x : S, CoreIsotopy (insert x P)) (M N : MarkedRiemannSurface S P) :
    HeightTransfer M N := by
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
  obtain ⟨L,kl,lj⟩ := exists_between gt
  have lp := zero_lt_one.trans (qc.1.trans_lt kl)
  have jp := lp.trans lj
  let H := L * h / J
  have hp : 0 < H := div_pos (mul_pos lp ph) jp
  have hh : H < h := (div_lt_iff₀ jp).mpr (by nlinarith)
  have ss : strip H ⊆ strip h := fun _ hz => lt_trans hz (div_lt_div_of_pos_right hh zero_lt_two)
  obtain ⟨k,pk,bd,_,φ,cφ,bφ,pφ,hol⟩ :=
    uniformize (qc.1.trans_lt kl) g (qc.mono kl.le) hp u (du.mono ss) (fun z hz => per z (ss hz))
  have final_bound : h ≤ J * k := by
    apply le_of_mul_le_mul_left _ lp
    rw [mul_left_comm L J,mul_comm J,← div_le_iff₀ jp]
    exact bd
  let w := M.f.symm ∘ u
  let v : ℂ := (H / 2 : ℝ) * Complex.I
  have vi : v.im = H / 2 := by simp [v]
  have vs : v ∈ strip h := by
    change |v.im| < h/2
    rw [vi,abs_of_pos (half_pos hp)]
    exact div_lt_div_of_pos_right hh zero_lt_two
  have cw : ContinuousOn w (strip H) := M.f.symm.continuous.comp_continuousOn (du.mono ss).continuousOn
  have safe (z) (hz : z ∈ strip H) : w z ∉ insert (w v) P := by
    intro hit
    rcases mem_insert_iff.mp hit with e|e
    · obtain ⟨n,eq⟩ := emb rfl z (ss hz) v vs (M.f.symm.injective e)
      change |z.im| < H/2 at hz
      rw [eq,Complex.add_im,Complex.intCast_im,add_zero,vi,abs_of_pos (half_pos hp)] at hz
      exact (lt_irrefl _ hz)
    · exact av z (ss hz) ⟨_,e,M.f.apply_symm_apply _⟩
  have pw (z) (hz : z ∈ strip H) : w (z+1) = w z := congrArg M.f.symm (per z (ss hz))
  have move := strip_move hp pk cw safe pw cφ bφ.mapsTo pφ
  have endpt (z : ℂ) : d (w z) = N.f.symm (g (u z)) := by simp [d,w]
  have mapped (z : ℂ) (hz : z ∈ strip k) (t : ℂ) (ht : t ∈ strip k)
      (e : g (u (φ z)) = g (u (φ t))) : ∃ n : ℤ, z = t + n := by
    obtain ⟨n,en⟩ := emb rfl _ (ss (bφ.mapsTo hz)) _ (ss (bφ.mapsTo ht)) (g.injective e)
    have hit : t + (n:ℂ) ∈ strip k := by simpa [strip] using ht
    exact ⟨n,bφ.injOn hz hit (en.trans (all_translations pφ t ht n).symm)⟩
  have simple (x y : ℝ) (e : g (u (φ x)) = g (u (φ y))) : ∃ n : ℤ, x = y + n := by
    obtain ⟨n,en⟩ := mapped _ (Strip.real pk x) _ (Strip.real pk y) e
    exact ⟨n,Complex.ofReal_injective (by push_cast; exact en)⟩
  have period (z : ℂ) (hz : z ∈ strip k) : g (u (φ (z+1))) = g (u (φ z)) := by
    rw [pφ _ hz,per _ (ss (bφ.mapsTo hz))]
  refine ⟨k,⟨pk,g ∘ u ∘ φ,hol,?_,period,simple,?_,fun _ => mapped⟩,final_bound⟩
  · rintro z hz ⟨p,inh,e⟩
    have fix : d '' P = P := rel.image_marking (by simp)
    have m : d (w (φ z)) ∈ P := by rw [endpt,← (show N.f p = g (u (φ z)) from e),
      Homeomorph.symm_apply_apply]; exact inh
    exact safe _ (bφ.mapsTo hz) (.inr (d.injective.mem_set_image.mp (fix.symm.subset m)))
  · have sf : Simple (fun s : ℝ => w s) :=
      ⟨cw.comp_continuous Complex.continuous_ofReal (Strip.real hp),
        fun x => by rw [Complex.ofReal_add,Complex.ofReal_one]; exact pw _ (Strip.real hp x),
        fun x y eq => inj x y (M.f.symm.injective eq)⟩
    have sg : Simple (fun s : ℝ => w (φ s)) := by
      refine ⟨(cw.comp cφ bφ.mapsTo).comp_continuous Complex.continuous_ofReal (Strip.real pk),?_,?_⟩
      · intro t
        dsimp only
        rw [Complex.ofReal_add,Complex.ofReal_one,pφ _ (Strip.real pk t)]
        exact pw _ (bφ.mapsTo (Strip.real pk t))
      · intro x y e
        exact simple x y (congrArg g (M.f.symm.injective e))
    have hv : w v ∉ range (fun s : ℝ => w s) := by
      rintro ⟨x,e⟩
      exact safe _ (Strip.real hp x) (.inl e)
    simpa only [Function.comp_def,endpt] using! transfer_core hc (punc (w v)) sf sg core hv move rel

end Teichmuller.Extremal
end
