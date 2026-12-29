/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.RealizeModel
public import Foundations.TeichmullerSpaces.MotionBasics

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Teichmuller.Extremal
/-! # Persistence of test cylinders during an isotopy

On a compact substrip the period gives a compact fundamental rectangle.
Its image misses the finitely many marked tracks for nearby times.
The simple real core moves by a free homotopy, hence stays in the right
isotopy class. No quasiconformal bound on the isotopy is needed.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Surface.Motion
open Collar Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P C : Set S}

theorem cylinder_model {N M : MarkedRiemannSurface S P}
    (eq : TeichmullerSpace.mk N = TeichmullerSpace.mk M)
    {h : ℝ} (test : RepresentsCylinder N C true h) : RepresentsCylinder M C true h := by
  let := M.topology
  let := M.charted
  let := N.topology
  let := N.charted
  obtain ⟨a,da,_,iso⟩ := TeichmullerSpace.mk_eq_mk.mp eq
  obtain ⟨pos,u,hol,av,per,inj,core,emb⟩ := test
  let b := (N.f.trans a).trans M.f.symm
  have rel : SurfaceIsotopicRel b.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
    have v := iso.postcomp M.f.symm
    rwa [show M.f.symm.toContinuousMap.comp M.f.toContinuousMap =
      (Homeomorph.refl S).toContinuousMap from by ext; exact M.f.symm_apply_apply _] at v
  have fix : b '' P = P := rel.image_marking (by simp)
  refine ⟨pos,a ∘ u,da.comp_mdifferentiableOn hol,?_,fun z hz => congrArg a (per z hz),
    fun x y e => inj x y (a.injective e),?_,fun t z hz w hw e => emb t z hz w hw (a.injective e)⟩
  · rintro z hz ⟨p,hp,e⟩
    have eq' : M.f.symm (a (u z)) = p := M.f.symm_apply_eq.mpr e.symm
    have hit : b (N.f.symm (u z)) ∈ P := by simp [b,eq',hp]
    have hh := b.injective.mem_set_image.mp (fix.symm.subset hit)
    exact av z hz ⟨_,hh,N.f.apply_symm_apply _⟩
  · have r := CurveIsotopic.change_marking rel (Q := P) (by simp)
      (range fun t : ℝ => N.f.symm (u t))
    rw [show ⇑(Homeomorph.refl S) = @id S from rfl, Set.image_id] at r
    refine core.trans (r.symm.trans ?_)
    rw [← range_comp]
    simpa [b,Function.comp_def] using
      (CurveIsotopic.refl P (range fun t : ℝ => b (N.f.symm (u t))))

theorem simple_isotopy (F : ThurstonMap S) {f g : ℝ → S}
    (sf : Simple f) (sg : Simple g) (he : EssentialCurve F.P (range f))
    (free : Free F.P f g) : CurveIsotopic F.P (range f) (range g) := by
  have hp : 3 ≤ F.P.ncard := by have := he.four_le F.sphere.some F.pcf; omega
  obtain ⟨A⟩ := geodesic_model F.sphere F.pcf hp (TeichmullerSpace.mk
    ((External.positive_marking (S := S) inferInstance F.sphere).choose_spec.marked F.P))
  obtain ⟨h,hh,iso⟩ := A.straightens _ he
  have first := of_iso (curve_simple A h hh) sf (curve_avoid A h)
    (by rw [curve_range]; exact iso.symm)
  exact iso.trans (to_iso A h hh sg (free.essential F.sphere F.pcf sf sg he)
    (first.trans free sf.period sg.period))

/-- Periodicity bounds the image of the inner strip by a compact set. -/
theorem inner_image {h k : ℝ} (pos : 0 < h) (lt : k < h) {u : ℂ → Y}
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip h))
    (per : ∀ z ∈ Strip h, u (z + 1) = u z) :
    ∃ K, IsCompact K ∧ u '' Strip k ⊆ K ∧ K ⊆ u '' Strip h := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let R := e ⁻¹' (Icc (0:ℝ) 1 ×ˢ Icc (-(k/2)) (k/2))
  have c : IsCompact R := e.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have sub : R ⊆ Strip h := by
    intro z hz
    have hy : z.im ∈ Icc (-(k/2)) (k/2) := hz.2
    exact lt_of_le_of_lt (abs_le.mpr hy) (by linarith)
  refine ⟨_,c.image_of_continuousOn (hol.continuousOn.mono sub),?_,image_mono sub⟩
  rintro _ ⟨z,hz,rfl⟩
  change |z.im| < k/2 at hz
  have hz' : z ∈ Strip h := hz.trans (by linarith)
  refine ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ),?_,periodic_strip pos hol
    (fun t => per _ (Strip.real pos _)) _ hz' _⟩
  change (z + ((-⌊z.re⌋ : ℤ) : ℂ)).re ∈ Icc (0:ℝ) 1 ∧
    (z + ((-⌊z.re⌋ : ℤ) : ℂ)).im ∈ Icc (-(k/2)) (k/2)
  simpa [Int.fract,sub_eq_add_neg] using
    And.intro (show Int.fract z.re ∈ Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
      (show z.im ∈ Icc (-(k/2)) (k/2) from abs_le.mp hz.le)


variable [CompactSpace S]

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
theorem inverse_path {a : I → SphereMarking S}
    (c : Continuous (fun p : I × S => (a p.1).val p.2)) :
    Continuous (fun p : I × Y => (a p.1).val.symm p.2) := by
  let e : I × S ≃ I × Y :=
    ⟨fun p => (p.1,(a p.1).val p.2),fun p => (p.1,(a p.1).val.symm p.2),
      fun p => Prod.ext rfl ((a p.1).val.symm_apply_apply _),
      fun p => Prod.ext rfl ((a p.1).val.apply_symm_apply _)⟩
  have ce : Continuous e := continuous_fst.prodMk c
  exact continuous_snd.comp ce.homeoOfEquivCompactToT2.symm.continuous

theorem persist (F : ThurstonMap S) (hc : EssentialCurve F.P C)
    {a : I → SphereMarking S} (c : Continuous (fun p : I × S => (a p.1).val p.2))
    {t : I} {h k : ℝ} (pos : 0 < k) (lt : k < h)
    (test : RepresentsCylinder ((a t).property.marked F.P) C true h) :
    ∀ᶠ s in 𝓝 t, RepresentsCylinder ((a s).property.marked F.P) C true k := by
  obtain ⟨ph,u,hol,av,per,inj,core,emb⟩ := test
  change ℂ → Y at u
  change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip h) at hol
  let : LocallyPathConnectedSpace I :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨K,comp,inside,sub⟩ := inner_image ph lt hol per
  let V := {s : I | ∀ p ∈ F.P, (a s).val p ∉ K}
  have hv : V ∈ 𝓝 t := by
    apply (eventually_all_finite F.pcf).mpr
    intro p hp
    have ct : Continuous (fun s => (a s).val p) := c.comp (continuous_id.prodMk continuous_const)
    apply (comp.isClosed.isOpen_compl.preimage ct).mem_nhds
    intro bad
    obtain ⟨z,hz,e⟩ := sub bad
    exact av z hz ⟨p,hp,e.symm⟩
  let r (s : I) (x : ℝ) := (a s).val.symm (u x)
  have simple (s) : Simple (r s) := by
    refine ⟨(a s).val.symm.continuous.comp
      (hol.continuousOn.comp_continuous Complex.continuous_ofReal (Strip.real ph)),?_,?_⟩
    · intro x
      exact congrArg (a s).val.symm (by rw [Complex.ofReal_add,Complex.ofReal_one]; exact per _ (Strip.real ph _))
    · exact fun x y eq => inj x y ((a s).val.symm.injective eq)
  have part : Strip k ⊆ Strip h := fun z hz => lt_of_lt_of_le (show |z.im| < k/2 from hz) (by linarith)
  have avoids {s : I} (hs : s ∈ V) (z) (hz : z ∈ Strip k) :
      u z ∉ (a s).val '' F.P := by
    rintro ⟨p,hp,e⟩
    exact hs p hp (e.symm ▸ inside (mem_image_of_mem u hz))
  filter_upwards [pathComponentIn_mem_nhds hv] with s hs
  obtain ⟨p,ip⟩ := hs
  have free : Free F.P (r t) (r s) := by
    apply free_iff.mpr
    left
    let H (z : I × I) := r (p z.1) (z.2:ℝ)
    have cu : Continuous (fun z : I × I => u (z.2:ℝ)) :=
      hol.continuousOn.comp_continuous (by fun_prop) (fun _ => Strip.real ph _)
    have ch : Continuous H := (inverse_path c).comp ((p.continuous.comp continuous_fst).prodMk cu)
    refine ⟨⟨_,ch⟩,?_,?_,?_,?_⟩
    · intro z hit
      exact avoids (ip z.1) _ (Strip.real pos z.2) ⟨_,hit,(a _).val.apply_symm_apply _⟩
    · intro v
      exact (simple (p v)).period.eq.symm
    · intro v
      change r (p 0) _ = _
      rw [p.source]
    · intro v
      change r (p 1) _ = _
      rw [p.target]
  have mem : s ∈ V := p.target ▸ ip 1
  refine ⟨pos,u,hol.mono part,avoids mem,fun z hz => per z (part hz),inj,?_,
    fun e z hz w hw => emb e z (part hz) w (part hw)⟩
  exact core.trans (simple_isotopy F (simple t) (simple s) (core.essential hc) free)

omit [CompactSpace S] in
theorem height_bound (F : ThurstonMap S) (hc : EssentialCurve F.P C)
    (x : TeichmullerSpace S F.P) {h : ℝ} {M : MarkedRiemannSurface S F.P}
    (eq : TeichmullerSpace.mk M = x) (test : RepresentsCylinder M C true h) :
    h ≤ cylinderHeight x C true := by
  have hp : 3 ≤ F.P.ncard := by have := hc.four_le F.sphere.some F.pcf; omega
  obtain ⟨_,_,_,H⟩ := External.simple_cyclic_cover F.sphere F.pcf hp hc hc.1.some.symm x
  unfold cylinderHeight
  refine le_csSup ?_ ⟨M,eq,test⟩
  apply H.bddAbove.mono
  rintro _ ⟨N,e,p,u,a,b,c,d,k,_⟩
  exact ⟨N,e,p,u,a,b,c,d,k,by simp⟩

local instance frameMetric (F : ThurstonMap S) : MetricSpace (TeichmullerSpace S F.P) :=
  teichMetric F

omit [CompactSpace S] in
theorem test_bound (F : ThurstonMap S) (hc : EssentialCurve F.P C)
    {x y : TeichmullerSpace S F.P} (py : 0 < cylinderHeight y C true)
    {h : ℝ} {M : MarkedRiemannSurface S F.P}
    (eq : TeichmullerSpace.mk M = x) (test : RepresentsCylinder M C true h) :
    h ≤ Real.exp (2 * dist x y) * cylinderHeight y C true := by
  let := HasStraightening.of_sphere F.sphere
  rw [teichMetric_dist F,← Surface.FiniteType.distance_sphere F.sphere]
  let := F.sphere.some.symm.compactSpace
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) y
  subst x
  have hp : 3 ≤ F.P.ncard := by have := hc.four_le F.sphere.some F.pcf; omega
  have ess := (Surface.FiniteType.essential_sphere F.sphere).mpr hc
  have tr : Teichmuller.Extremal.HeightTransfer M N := Teichmuller.Extremal.height_transfer_negative F.pcf (.inl ⟨F.sphere,hp⟩) M N
  obtain ⟨g,qc,_,iso⟩ := (External.teich_extremal F.pcf (Or.inl F.sphere) M N _).2 le_rfl
  apply (div_le_iff₀ py).mp
  refine le_of_forall_gt_imp_ge_of_dense fun J gt => (div_le_iff₀ py).mpr ?_
  obtain ⟨l,t,le⟩ := tr g qc iso gt ess test
  exact le.trans (mul_le_mul_of_nonneg_left (height_bound F hc _ rfl t)
    ((Real.exp_pos _).trans gt).le)

end Surface.Motion
end
