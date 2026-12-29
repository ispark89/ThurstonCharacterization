/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.SurfaceAnnulus
public import Foundations.SurfaceTopology.Curves.CircleLiftInterpolation

/-! # Extending an increasing reparametrization

Interpolate on the real-line cover of the curve. Taper the time of this
isotopy to zero at both ends of a closed collar and extend by the identity.
The support stays in that compact collar. -/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Disk Surface.Isotopy
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] {f : ℝ → S} {u : ℝ → ℝ}

private def half : I := ⟨1/2,by norm_num,by norm_num⟩

private def taper (s t : I) : I :=
  ⟨(s:ℝ)*(1-|2*(t:ℝ)-1|),by
    have a : |2*(t:ℝ)-1| ≤ 1 := abs_le.mpr (by constructor <;>
      linarith [t.property.1,t.property.2])
    exact ⟨mul_nonneg s.property.1 (sub_nonneg.mpr a),
      (mul_le_of_le_one_right s.property.1 (sub_le_self _ (abs_nonneg _))).trans s.property.2⟩⟩

private theorem taper_cont : Continuous (fun z : I × I => taper z.1 z.2) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem taper_start (t : I) : taper 0 t = 0 := by
  apply Subtype.ext
  simp [taper]

private theorem taper_edge (s t : I) (h : t = 0 ∨ t = 1) : taper s t = 0 := by
  rcases h with rfl|rfl <;> apply Subtype.ext <;> norm_num [taper]

private theorem taper_end : taper 1 half = 1 := by
  apply Subtype.ext
  norm_num [taper,half]

variable {D : Set S}

/-- A compact subannulus with the actual center curve as its first coordinate. -/
private theorem collar_core (b : Bicollar D) :
    ∃ (A : Set S) (e : D × I ≃ₜ A) (_j : Circle ≃ₜ D), ∀ z : D, (e (z,half)).val = z.val := by
  obtain ⟨g,ig,center⟩ := b
  let g₀ (z : Circle) := g (z,0)
  have cg₀ : Continuous g₀ := g.continuous.comp (continuous_id.prodMk continuous_const)
  have ig₀ : Injective g₀ := fun _ _ h => congrArg Prod.fst (ig h)
  let j := (cg₀.isClosedEmbedding ig₀).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr center)
  let := j.compactSpace
  let a (x : D × I) := g (j.symm x.1,(x.2:ℝ)-1/2)
  have ca : Continuous a := g.continuous.comp ((j.symm.continuous.comp continuous_fst).prodMk
    ((continuous_subtypeVal.comp continuous_snd).sub continuous_const))
  have ia : Injective a := by
    intro x y h
    obtain ⟨c,d⟩ := Prod.mk.inj (ig h)
    exact Prod.ext (j.symm.injective c) (Subtype.ext (sub_left_inj.mp d))
  refine ⟨_,(ca.isClosedEmbedding ia).isEmbedding.toHomeomorph,j,fun z => ?_⟩
  change g (j.symm z,1/2-1/2) = z.val
  rw [sub_self]
  exact congrArg Subtype.val (j.apply_symm_apply z)

variable [ChartedSpace Plane S]

/-- Extend any isotopy of a bicollared circle to an ambient isotopy with
compact support. The reparametrization prescribed at the end is exact. -/
theorem extend_core_isotopy (b : Bicollar D) (F : C(I × D,D))
    (bij : ∀ s, Bijective (fun z => F (s,z))) (start : ∀ z, F (0,z) = z) :
    ∃ K : Set S, IsCompact K ∧ ∃ h : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap h.toContinuousMap Kᶜ ∧
      ∀ z : D, h z.val = (F (1,z)).val := by
  obtain ⟨A,e,j,mid⟩ := collar_core b
  let := j.compactSpace
  let W (z : I × D × I) := (F (taper z.1 z.2.2,z.2.1),z.2.2)
  have cw : Continuous W := by
    have c : Continuous (fun z : I × D × I => z.2.2) := continuous_snd.comp continuous_snd
    exact (F.continuous.comp ((taper_cont.comp
      (continuous_fst.prodMk c)).prodMk (continuous_fst.comp continuous_snd))).prodMk c
  have home (s : I) : IsHomeomorph (fun x => W (s,x)) := by
    have bi : Bijective (fun x => W (s,x)) := by
      constructor
      · rintro ⟨x,t⟩ ⟨y,r⟩ h
        obtain ⟨a,d⟩ := Prod.mk.inj h
        change t = r at d
        subst r
        exact Prod.ext ((bij (taper s t)).1 a) rfl
      · rintro ⟨y,t⟩
        obtain ⟨x,hx⟩ := (bij (taper s t)).2 y
        exact ⟨(x,t),Prod.ext hx rfl⟩
    have c : Continuous (Equiv.ofBijective _ bi) :=
      cw.comp (continuous_const.prodMk continuous_id)
    exact c.homeoOfEquivCompactToT2.isHomeomorph
  let H (z : I × A) := e (W (z.1,e.symm z.2))
  have ch : Continuous H := e.continuous.comp
    (cw.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  have h0 (x : A) : H (0,x) = x := by
    simp only [H,W,taper_start,start,Prod.mk.eta,e.apply_symm_apply]
  have hh (s : I) : IsHomeomorph (fun x => H (s,x)) :=
    e.isHomeomorph.comp ((home s).comp e.symm.isHomeomorph)
  have edge (s : I) (x : A) (hx : x.val ∈ frontier A) : H (s,x) = x := by
    have t : (e.symm x).2 = 0 ∨ (e.symm x).2 = 1 :=
      surface_annulus_frontier ((j.prodCongr (Homeomorph.refl I)).trans e) x hx
    simp only [H,W,taper_edge s _ t,start,Prod.mk.eta,e.apply_symm_apply]
  have comp : IsCompact A := isCompact_iff_compactSpace.mpr e.compactSpace
  obtain ⟨h,i,onA,_⟩ := extend_supported_isotopy comp.isClosed disjoint_compl_right
    ⟨H,ch⟩ h0 hh edge
  refine ⟨A,comp,h,i,fun z => ?_⟩
  rw [← mid z,onA (e (z,half))]
  change (H (1,e (z,half))).val = _
  simp only [H,e.symm_apply_apply,W,taper_end,mid]

/-- An increasing lift of degree one on a parametrized bicollared circle
is induced by an ambient homeomorphism isotopic to the identity rel the
complement of a compact set. -/
theorem reparam_isotopy (hf : Simple f) (b : Bicollar (range f))
    (inc : StrictMono u) (cu : Continuous u) (p : ∀ t, u (t+1) = u t + 1) :
    ∃ K : Set S, IsCompact K ∧ ∃ h : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap h.toContinuousMap Kᶜ ∧
      ∀ t, h (f t) = f (u t) := by
  obtain ⟨F,bij,start,last⟩ := interpolate_lift hf inc cu p
  obtain ⟨K,c,h,i,e⟩ := extend_core_isotopy b F bij start
  exact ⟨K,c,h,i,fun t =>
    (e (rangeFactorization f t)).trans (congrArg Subtype.val (last t))⟩

end Surface.Epstein
end
#print axioms Surface.Epstein.reparam_isotopy

