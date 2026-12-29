/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexEdgeIncidence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval UpperHalfPlane
noncomputable section
namespace Surface.Disk

variable {S E : Type} [TopologicalSpace S] [T2Space S]

/-- A compact nondegenerate straight segment in an open subset of the
complex plane admits a two-sided strip in that subset. Its middle
parametrization is the affine segment. -/
theorem affine_segment_strip {x y : ℂ} (ne : x ≠ y) {W : Set ℂ}
    (wo : IsOpen W) (ws : segment ℝ x y ⊆ W) :
    ∃ F : C(I × ℝ,ℂ), Injective F ∧ range F ⊆ W ∧
      ∀ t, F (t,0) = Path.segment x y t := by
  let d := y-x
  have dn : d ≠ 0 := sub_ne_zero.mpr ne.symm
  let G (p : ℝ × (I × ℝ)) := x + d * ((p.2.1.val:ℂ) + (p.1*p.2.2:ℝ)*Complex.I)
  have cg : Continuous G := by unfold G; fun_prop
  have g0 (t : I) : G (0,(t,0)) = Path.segment x y t := by
    simp only [Path.segment_apply,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,G,d,
      mul_zero,Complex.ofReal_zero,zero_mul,add_zero,Complex.real_smul]
    ring
  let B : Set (I × ℝ) := univ ×ˢ Icc (-Real.pi/2) (Real.pi/2)
  have bc : IsCompact B := isCompact_univ.prod isCompact_Icc
  have zW (v : I × ℝ) (_hv : v ∈ B) : G (0,v) ∈ W := by
    have eq : G (0,v) = G (0,(v.1,0)) := by simp [G]
    rw [eq,g0]
    exact ws (by rw [← Path.range_segment]; exact mem_range_self _)
  have ev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ v ∈ B, G (ε,v) ∈ W :=
    bc.eventually_forall_of_forall_eventually (fun v hv =>
      cg.continuousAt.preimage_mem_nhds (wo.mem_nhds (zW v hv)))
  obtain ⟨ρ,rp,rs⟩ := Metric.mem_nhds_iff.mp ev
  let ε := ρ/2
  have ep : 0 < ε := by dsimp [ε]; positivity
  have eW := rs (show ε ∈ ball 0 ρ from by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ep]; dsimp [ε]; linarith)
  let F : C(I × ℝ,ℂ) := ⟨fun v => G (ε,(v.1,Real.arctan v.2)),cg.comp
    (continuous_const.prodMk (continuous_fst.prodMk (Real.continuous_arctan.comp continuous_snd)))⟩
  refine ⟨F,?_,?_,?_⟩
  · intro v w eq
    have a : ((v.1.val:ℂ) + (ε*Real.arctan v.2:ℝ)*Complex.I) =
        ((w.1.val:ℂ) + (ε*Real.arctan w.2:ℝ)*Complex.I) :=
      mul_left_cancel₀ dn (add_left_cancel eq)
    have re := congrArg Complex.re a
    have im := congrArg Complex.im a
    simp at re im
    exact Prod.ext (Subtype.ext re) (im.resolve_right ep.ne')
  · rintro _ ⟨v,rfl⟩
    apply eW (v.1,Real.arctan v.2)
    refine ⟨mem_univ _,?_⟩
    change -Real.pi/2 ≤ Real.arctan v.2 ∧ Real.arctan v.2 ≤ Real.pi/2
    exact ⟨by linarith [(Real.arctan_mem_Ioo v.2).1],(Real.arctan_mem_Ioo v.2).2.le⟩
  · intro t
    change G (ε,(t,Real.arctan 0)) = _
    rw [Real.arctan_zero,← g0]
    simp [G]

variable [MetricSpace E] [CompactSpace S]

omit [CompactSpace S] in
/-- An injective projection of a compact affine Voronoi face has a
two-sided strip. Local injectivity of the projection extends cell
injectivity to an open neighborhood before the strip is chosen.
The strip uses the original path parametrization, even if that
parametrization was not the affine one. -/
theorem ProjectedBisectorArc.two_sided_strip
    {F : AffineDistanceCoordinates E} {T : E → S} {K : Set S} {a b : E}
    (p : ProjectedBisectorArc F T K a b) {R : Set ℂ}
    (e : E ≃ₜ R) (ro : IsOpen R) (coord : ∀ z, (e z).val = F.coord z)
    (ct : Continuous T) (loc : IsLocallyInjective T)
    (cp : IsCompact (metricVoronoi (T ⁻¹' K) a))
    (inj : InjOn T (metricVoronoi (T ⁻¹' K) a)) :
    ∃ G : C(I × ℝ,S), Injective G ∧ ∀ t, G (t,0) = p.path t := by
  let B := metricBisector (T ⁻¹' K) a b
  obtain ⟨U,uo,us,ui⟩ := inj.exists_isOpen_superset cp
    (fun x _ => ct.continuousAt) (fun x _ => by
      obtain ⟨V,vo,vx,vi⟩ := loc x
      exact ⟨V,vo.mem_nhds vx,vi⟩)
  let W := Subtype.val '' (e '' U)
  have wo : IsOpen W := ro.isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ uo)
  have sub : segment ℝ p.x p.y ⊆ W := by
    rw [← p.segment_eq]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨e z,mem_image_of_mem _ (us hz.1),coord z⟩
  have ne : p.x ≠ p.y := by
    intro he
    have si : Set.Subsingleton (F.coord '' B) := by
      rw [show F.coord '' B = segment ℝ p.x p.y from p.segment_eq,he,segment_same]
      exact subsingleton_singleton
    have bi : Set.Subsingleton B := by
      intro z hz w hw
      exact e.injective (Subtype.ext ((coord z).trans ((si (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)).trans (coord w).symm)))
    have ri : Set.Subsingleton (range p.path) := by
      rw [p.face]
      exact bi.image _
    exact zero_ne_one (p.injective (ri (mem_range_self 0) (mem_range_self 1)))
  obtain ⟨L,li,lW,l0⟩ := affine_segment_strip ne wo sub
  have lR (v : I × ℝ) : L v ∈ R := by
    obtain ⟨w,_,ew⟩ := lW (mem_range_self v)
    exact ew ▸ w.property
  let ψ (v : I × ℝ) := e.symm ⟨L v,lR v⟩
  have cψ : Continuous ψ := e.symm.continuous.comp (L.continuous.subtype_mk _)
  have ψU (v : I × ℝ) : ψ v ∈ U := by
    obtain ⟨w,⟨z,hz,ez⟩,ew⟩ := lW (mem_range_self v)
    have ee : e z = ⟨L v,lR v⟩ := Subtype.ext (by rw [ez,ew])
    change e.symm ⟨L v,lR v⟩ ∈ U
    rw [← ee,e.symm_apply_apply]; exact hz
  let H : C(I × ℝ,S) := ⟨T ∘ ψ,ct.comp cψ⟩
  have hi : Injective H := by
    intro v w eq
    have h := ui (ψU v) (ψU w) eq
    exact li (congrArg Subtype.val (e.symm.injective h))
  let γ (t : I) := H (t,0)
  have cγ : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
  have iγ : Injective γ := fun t s eq => congrArg Prod.fst (hi eq)
  have rg : range γ = range p.path := by
    rw [p.face]
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      have eq : F.coord (ψ (t,0)) = L (t,0) := by
        rw [← coord,e.apply_symm_apply]
      have m : F.coord (ψ (t,0)) ∈ F.coord '' B := by
        rw [eq,l0,p.segment_eq,← Path.range_segment]; exact mem_range_self _
      obtain ⟨w,hw,ew⟩ := m
      have eq' : w = ψ (t,0) := e.injective (Subtype.ext
        ((coord w).trans (ew.trans (coord _).symm)))
      exact ⟨ψ (t,0),eq' ▸ hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have m : F.coord w ∈ range (Path.segment p.x p.y) := by
        rw [Path.range_segment,← p.segment_eq]; exact mem_image_of_mem _ hw
      obtain ⟨t,ht⟩ := m
      have eq : (e (ψ (t,0))).val = F.coord w := by
        change (e (e.symm ⟨L (t,0),lR (t,0)⟩)).val = _
        rw [e.apply_symm_apply]
        exact (l0 t).trans ht
      refine ⟨t,congrArg T (e.injective (Subtype.ext (eq.trans (coord w).symm)))⟩
  let j := (cγ.isClosedEmbedding iγ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg)
  let u (t : I) := j.symm ⟨p.path t,mem_range_self t⟩
  have cu : Continuous u := j.symm.continuous.comp (p.path.continuous.subtype_mk _)
  have eq (t : I) : γ (u t) = p.path t := congrArg Subtype.val (j.apply_symm_apply _)
  have iu : Injective u := fun t s h => p.injective ((eq t).symm.trans ((congrArg γ h).trans (eq s)))
  exact ⟨⟨fun v => H (u v.1,v.2),H.continuous.comp ((cu.comp continuous_fst).prodMk continuous_snd)⟩,
    fun v w h => by
      have k : (u v.1,v.2) = (u w.1,w.2) := hi h
      have e1 : u v.1 = u w.1 := congrArg Prod.fst k
      have e2 := congrArg (fun q : I × ℝ => q.2) k
      exact Prod.ext (iu e1) e2,eq⟩

end Surface.Disk
end
