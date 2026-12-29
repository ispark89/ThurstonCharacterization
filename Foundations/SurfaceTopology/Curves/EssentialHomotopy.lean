/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves
public import Foundations.SurfaceTopology.Covering.Peripheral

@[expose] public section
/-! # Free homotopy preserves essentiality on punctured spheres

A peripheral simple representative can be shrunk near a single point.
A coordinate with zero and pole in opposite components of the original
circle has a local logarithm near that point. Lifting the homotopy along
the exponential would give a continuous logarithm on the original
circle, contradicting separation.
-/
open Surface Thurston Set Function Topology
open scoped unitInterval
noncomputable section
namespace Surface.Curves

variable {S : Type} [TopologicalSpace S] {P : Set S} {f g : ℝ → S}

omit [TopologicalSpace S] in
theorem covers_I (per : Periodic f 1) (t : ℝ) : ∃ s : I, f (s:ℝ) = f t := by
  refine ⟨⟨Int.fract t,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩,?_⟩
  change f (Int.fract t) = _
  simpa only [zsmul_eq_mul,mul_one,Int.fract_add_floor] using
    (per.zsmul ⌊t⌋ (Int.fract t)).symm

theorem Free.avoid (h : Free P f g) (per : Periodic f 1) (t : ℝ) : f t ∉ P := by
  obtain ⟨s,eq⟩ := covers_I per t
  obtain ⟨_,_,H,av,_,first,_⟩ := h
  rw [← eq,← first]
  exact av _

theorem Simple.descend [T2Space S] (hf : Simple f) (F : S → ℂ) (l : ContinuousMap I ℂ)
    (hl : ∀ s : I, Complex.exp (l s) = F (f (s:ℝ))) (loop : l 0 = l 1) :
    ∃ v : ContinuousMap (range f) ℂ, ∀ z, Complex.exp (v z) = F z := by
  let e : ContinuousMap I (range f) :=
    ⟨fun s => ⟨f (s:ℝ),mem_range_self _⟩,(hf.cont.comp continuous_subtypeVal).subtype_mk _⟩
  have sur : Surjective e := by
    rintro ⟨_,t,rfl⟩
    obtain ⟨s,hs⟩ := covers_I hf.period t
    exact ⟨s,Subtype.ext hs⟩
  have qt := e.continuous.isClosedMap.isQuotientMap e.continuous sur
  have fact : FactorsThrough (⇑l) (⇑e) := by
    intro s t eq
    obtain ⟨k,hk⟩ := hf.inj s t (congrArg Subtype.val eq)
    have ks : -1 ≤ k := by
      have : (-1:ℝ) ≤ k := by linarith [s.2.1,t.2.2]
      exact_mod_cast this
    have kt : k ≤ 1 := by
      have : (k:ℝ) ≤ 1 := by linarith [s.2.2,t.2.1]
      exact_mod_cast this
    interval_cases k <;> norm_num at hk
    · rwa [show s = 0 from Subtype.ext (by change (s:ℝ) = 0;linarith [s.2.1,t.2.2]),
           show t = 1 from Subtype.ext (by change (t:ℝ) = 1;linarith [s.2.1,t.2.2])]
    · exact congrArg l (Subtype.ext hk)
    · rw [show s = 1 from Subtype.ext (by change (s:ℝ) = 1;linarith [s.2.2,t.2.1]),
          show t = 0 from Subtype.ext (by change (t:ℝ) = 0;linarith [s.2.2,t.2.1])]
      exact loop.symm
  refine ⟨qt.lift l fact,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := sur z
  have e' : qt.lift l fact (e t) = l t := DFunLike.congr_fun (qt.lift_comp l fact) t
  rw [e']
  exact hl t

/-- Move a local logarithm backwards through a free homotopy. -/
theorem Free.small_log [T2Space S] (h : Free P f g) (hf : Simple f)
    (F : S → ℂ) (cf : ContinuousOn F Pᶜ) (nf : ∀ z ∉ P, F z ≠ 0)
    (c : ℂ) (nc : c ≠ 0) (small : ∀ t, F (g t) / c ∈ Complex.slitPlane) :
    ∃ v : ContinuousMap (range f) ℂ, ∀ z, Complex.exp (v z) = F z := by
  obtain ⟨ε,_,H,av,loop,start,last⟩ := h
  let B : ContinuousMap (I × I) {z : ℂ // z ≠ 0} :=
    ⟨fun z => ⟨F (H (σ z.1,z.2)),nf _ (av _)⟩,
      (cf.comp_continuous (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)) (fun _ => av _)).subtype_mk _⟩
  have B0 (s : I) : (B (0,s)).val = F (g (ε*(s:ℝ))) := by
    change F (H (σ 0,s)) = _
    rw [unitInterval.symm_zero,last]
  have B1 (s : I) : (B (1,s)).val = F (f (s:ℝ)) := by
    change F (H (σ 1,s)) = _
    rw [unitInterval.symm_one,start]
  have closed (t) : B (t,0) = B (t,1) :=
    Subtype.ext (congrArg F (loop _))
  have slit (s : I) : (B (0,s)).val / c ∈ Complex.slitPlane := by rw [B0];exact small _
  let l : ContinuousMap I ℂ :=
    ⟨fun s => Complex.log ((B (0,s)).val / c) + Complex.log c,
      (((continuous_subtypeVal.comp (B.continuous.comp
        (continuous_const.prodMk continuous_id))).div_const c).clog slit).add continuous_const⟩
  have cv := Complex.isCoveringMap_exp
  have base (s : I) : B (0,s) = (⟨Complex.exp (l s),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    change (B (0,s)).val = Complex.exp (Complex.log ((B (0,s)).val / c) + Complex.log c)
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (slit s)),
      Complex.exp_log nc,div_mul_cancel₀ _ nc]
  let L := cv.liftHomotopy B l base
  have lift (z) : (⟨Complex.exp (L z),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = B z :=
    congrFun (cv.liftHomotopy_lifts B l base) z
  have ends : (fun t => L (t,0)) = fun t => L (t,1) := by
    refine cv.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 0 ?_
    · exact funext fun t => (lift _).trans ((closed t).trans (lift _).symm)
    · have eq : l 0 = l 1 := by
        change Complex.log ((B (0,0)).val / c) + _ = Complex.log ((B (0,1)).val / c) + _
        rw [closed]
      exact (cv.liftHomotopy_zero B l base 0).trans (eq.trans (cv.liftHomotopy_zero B l base 1).symm)
  exact hf.descend F ⟨fun s => L (1,s),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
    (fun s => (congrArg Subtype.val (lift (1,s))).trans (B1 s)) (congrFun ends 1)

/-- On a marked sphere an embedded representative freely homotopic to
an essential circle is essential, in either orientation. -/
theorem Free.essential [T2Space S] (h : Free P f g) (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hf : Simple f) (hg : Simple g) (he : EssentialCurve P (range f)) :
    EssentialCurve P (range g) := by
  obtain ⟨e⟩ := sphere
  have ng := (h.symm hf.period hg.period).avoid hg.period
  have dis := hg.disjoint ng
  refine ⟨hg.circle,dis,fun x hx => ?_⟩
  by_contra bad
  have thin : (P ∩ connectedComponentIn (range g)ᶜ x).Subsingleton := by
    intro a ha b hb
    exact by_contra fun ne => bad ⟨a,ha.1,b,hb.1,ne,ha.2,hb.2⟩
  obtain ⟨w,shrink⟩ := Peripheral.shrink e fin hg.circle dis hx thin
  obtain ⟨F,cf,nf,cw,nw,nlog⟩ := Pants.no_log_between (he.image e rfl) (e w)
  let c := F (e w)
  have a : F (e w) / c ∈ Complex.slitPlane := by simp [c,nw]
  have nb : {z | F (e z) / c ∈ Complex.slitPlane} ∈ 𝓝 w :=
    ((cw.comp e.continuous.continuousAt).div_const c).preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds a)
  obtain ⟨u,⟨H,hH⟩,maps⟩ := shrink _ nb
  have uiso : CurveIsotopic P (range g) (range (u ∘ g)) :=
    ⟨u,⟨H.symm,fun t => hH (σ t)⟩,(Set.range_comp _ _).symm⟩
  have hu : Simple (u ∘ g) :=
    ⟨u.continuous.comp hg.cont,fun t => congrArg u (hg.period t),
      fun s t eq => hg.inj _ _ (u.injective eq)⟩
  have free := h.trans (of_iso hg hu ng uiso) hg.period hu.period
  have av {z : S} (hz : z ∉ P) : e z ∉ e '' P :=
    fun hi => hz (e.injective.mem_set_image.mp hi)
  obtain ⟨v,log⟩ := free.small_log hf (F ∘ e) (cf.comp e.continuous.continuousOn (fun _ m => av m))
    (fun z hz => nf _ (av hz)) c nw (fun t => maps (mem_range_self t))
  let := e.symm.compactSpace
  have cl : IsClosedEmbedding (Subtype.val : range f → S) :=
    (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace).isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨V,hV⟩ := ContinuousMap.exists_extension' cl v
  apply nlog (V.comp e.symm.toContinuousMap)
  rintro _ ⟨z,hz,rfl⟩
  change Complex.exp (V (e.symm (e z))) = _
  rw [e.symm_apply_apply,show V z = v ⟨z,hz⟩ from congrFun hV ⟨z,hz⟩]
  exact log _

end Surface.Curves
end
