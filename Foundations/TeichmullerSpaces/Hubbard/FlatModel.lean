/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MetricUniqueness

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}

/-- A realization of the target distances on a metric copy of the source. -/
structure FlatModel (q : QuadraticDifferential P) (K : ℝ) where
  space : Type
  [metric : MetricSpace space]
  e : X ≃ₜ space
  chord : ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
    ∀ u v : ℂ, segment ℝ u v ⊆ D →
      dist (e (f u)) (e (f v)) ≤ ‖stretch 1 (1/K) (v-u)‖

attribute [instance] FlatModel.metric

omit [T2Space X] in
theorem FlatModel.chart (M : FlatModel q K) (C : StretchAtlas q h pos) :
    ChartDistances C (M.e ∘ h.symm) := by
  refine ⟨(M.e.continuous.comp h.symm.continuous).continuousOn,?_⟩
  intro z hz
  have m : h.symm z ∈ (singularSet q)ᶜ := fun w => hz ⟨_,w,h.apply_symm_apply z⟩
  rw [← C.cover] at m
  obtain ⟨i,x,hx,ex⟩ := mem_iUnion.mp m
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp (C.op i) x hx
  let V := h '' (C.f i '' Metric.ball x r)
  have o : IsOpen V := h.isOpenMap _ (band_image_open Metric.isOpen_ball ((C.nat i).mono sub))
  have inc : V ⊆ C.g i '' C.E i := by
    unfold StretchAtlas.g StretchAtlas.E
    rw [transported_image]
    exact image_mono (image_mono sub)
  refine ⟨i,V,o.mem_nhds ⟨_,⟨x,Metric.mem_ball_self rp,ex⟩,h.apply_symm_apply z⟩,inc,?_⟩
  have pull (u : ℂ) (hu : u ∈ C.D i) (m : C.g i (stretchHomeo pos u) ∈ V) :
      u ∈ Metric.ball x r := by
    rw [StretchAtlas.g,transported_apply] at m
    obtain ⟨_,⟨w,hw,rfl⟩,e⟩ := m
    rwa [(C.inj i hu (sub hw) (h.injective e.symm))]
  rintro _ ⟨u,hu,rfl⟩ mu _ ⟨v,hv,rfl⟩ mv
  have seg := ((convex_ball x r).segment_subset (pull u hu mu) (pull v hv mv)).trans sub
  simp only [Function.comp_apply,StretchAtlas.g,transported_apply,Homeomorph.symm_apply_apply]
  change _ ≤ ‖stretch 1 (1/K) v - stretch 1 (1/K) u‖
  rw [← map_sub]
  exact M.chord (C.op i) (C.nat i) u v seg

/-- A bounded scalar test satisfying the infinitesimal distance inequality
in every natural chart. The bound provides a finite supremum. -/
structure FlatTest (q : QuadraticDifferential P) (K : ℝ) where
  val : X → ℝ
  ct : Continuous val
  range : ∀ x, val x ∈ Icc 0 1
  bound : ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
    ∀ z ∈ D, ∀ᶠ w in 𝓝 z, dist (val (f z)) (val (f w)) ≤ ‖stretch 1 (1/K) (w-z)‖

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
instance : Nonempty (FlatTest q K) :=
  ⟨⟨fun _ => 0,continuous_const,fun _ => ⟨le_rfl,zero_le_one⟩,
    fun _ _ _ _ => Eventually.of_forall fun _ => by simp⟩⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem FlatTest.chord (φ : FlatTest q K) (op : IsOpen D) (nf : NaturalDevelopment q D f)
    (u v : ℂ) (seg : segment ℝ u v ⊆ D) :
    dist (φ.val (f u)) (φ.val (f v)) ≤ ‖stretch 1 (1/K) (v-u)‖ := by
  let z := fun t : ℝ => u + t • (v-u)
  have ct : Continuous z := by unfold z; fun_prop
  have zd : MapsTo z (Icc 0 1) D := by
    intro t ht
    apply seg
    refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
    simp [z,sub_smul,smul_sub]; abel
  let V := ‖stretch 1 (1/K) (v-u)‖
  let S := {t : ℝ | dist (φ.val (f u)) (φ.val (f (z t))) ≤ t * V}
  have cl : IsClosed (S ∩ Icc 0 1) := by
    have h : ContinuousOn (fun t => t * V - dist (φ.val (f u)) (φ.val (f (z t)))) (Icc 0 1) :=
      (continuousOn_id.mul continuousOn_const).sub (continuous_dist.comp_continuousOn
        (continuousOn_const.prodMk (φ.ct.comp_continuousOn
          (nf.hol.continuousOn.comp ct.continuousOn zd))))
    rw [inter_comm]
    simpa [S,preimage_ofPred_eq,Ici,sub_nonneg] using
      h.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
  have m : (1:ℝ) ∈ S := by
    apply cl.mem_of_ge_of_forall_exists_gt (by simp [S,z]) zero_le_one
    rintro x ⟨hx,xa,xb⟩
    have l := ct.continuousAt.eventually (φ.bound op nf _ (zd ⟨xa,xb.le⟩))
    obtain ⟨y,xy,yb,m⟩ := ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
      (((eventually_lt_nhds xb).and l).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨y,?_,xy,yb.le⟩
    have e : z y - z x = (y-x) • (v-u) := by simp [z,sub_smul]
    rw [e,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr xy)] at m
    change dist (φ.val (f u)) (φ.val (f (z x))) ≤ x * V at hx
    change dist (φ.val (f u)) (φ.val (f (z y))) ≤ y * V
    unfold V at *
    linarith [dist_triangle (φ.val (f u)) (φ.val (f (z x))) (φ.val (f (z y)))]
  simpa [S,z,V] using m
end Teichmuller.Hubbard
