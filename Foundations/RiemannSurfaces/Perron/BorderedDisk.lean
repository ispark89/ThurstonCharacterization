/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Univalence
public import Foundations.RiemannSurfaces.ComplexInverse
@[expose] public section

open InnerProductSpace Filter Topology Set Metric Complex
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] {i : X → Y} {B : Set Y} {C : Cut i B}

lemma HarmonicOff.cont {G : Z → ℝ} {p : Z} (d : HarmonicOff G p) {x : Z} (n : x ≠ p) :
    ContinuousAt G x := by
  let j := chartAt ℂ x
  have s : x ∈ j.source := mem_chart_source ℂ x
  have h := d j (chart_mem_atlas ℂ x) (j x) (j.map_source s) (by rwa [j.left_inv s])
  apply (h.1.continuousAt.comp (j.continuousAt s)).congr
  filter_upwards [j.open_source.mem_nhds s] with w hw
  simp [j.left_inv hw]

lemma Filling.compact_levels [CompactSpace Y] [T2Space Z] (A : Filling C Z)
    (ι : Y → Z) (ci : ContinuousOn ι Bᶜ)
    (left : ∀ z ∈ A.E.source, ι (i (A.E z)) = z)
    {G : Z → ℝ} {U : Y → ℝ} (d : HarmonicOff G (A.e.symm 0)) (c : Continuous U)
    (b : ∀ y ∈ B, U y = 0) (eq : EqOn G (U ∘ i ∘ A.E) A.E.source) :
    VanishesAtEnds G (A.e.symm 0) := by
  intro a p
  let K := {y | a ≤ U y}
  have k : IsCompact K := (isClosed_le continuous_const c).isCompact
  have s : K ⊆ Bᶜ := by
    intro y hy n
    exact p.not_ge ((show a ≤ U y from hy).trans_eq (b y n))
  have m := k.image_of_continuousOn (ci.mono s)
  have r := (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn
    (A.e.continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2)).trans A.inc))
  apply (r.union m).of_isClosed_subset
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have n := not_or.mp (show ¬(x = A.e.symm 0 ∨ a ≤ G x) from hx)
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({A.e.symm 0} : Set Z)ᶜ from n.1),
      (d.cont n.1).eventually (gt_mem_nhds (not_le.mp n.2))] with y hy l
    exact not_or.mpr ⟨hy,not_le.mpr l⟩
  intro z hz
  by_cases n : z ∈ A.e.symm '' closedBall 0 1
  · exact Or.inl n
  have t : z ∈ A.E.source := by rwa [A.src]
  have u : a ≤ G z := Or.resolve_left hz (by rintro rfl; exact n ⟨0,mem_closedBall_self zero_le_one,rfl⟩)
  exact Or.inr ⟨_,u.trans_eq (eq t),left _ t⟩

theorem Filling.disk [T2Space X] [T2Space Y] [T2Space Z] [CompactSpace Y]
    [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] [SecondCountableTopology Z]
    (A : Filling C Z) (h : Border i) (p : Peaks i)
    (ι : Y → Z) (ci : ContinuousOn ι Bᶜ)
    (left : ∀ z ∈ A.E.source, ι (i (A.E z)) = z) :
    ∃ f : Z ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f (A.e.symm 0)).val = 0 := by
  obtain ⟨G,U,v,d,pos,_,dv,e,c,b,q⟩ := A.green h p
  have k := A.compact_levels ι ci left d c b q
  have a : HarmonicOnNhd ((G ∘ A.e.symm) + pole 0) (ball 0 2) := by
    intro z hz
    apply (harmonicAt_congr_nhds _).mpr (dv z hz)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [Pi.add_apply,Function.comp_apply,e w hw,sub_add_cancel]
  obtain ⟨f,t,j,_⟩ := green_disk A.he (by norm_num : (0:ℝ) < 2)
    (ball_subset_closedBall.trans A.inc) d a pos k
  exact ⟨f,t,j⟩

def back (f : Z ≃ₜ DiskSpace) (z : ℂ) : Z :=
  if h : z ∈ ball (0:ℂ) 1 then f.symm ⟨z,h⟩ else f.symm ⟨0,mem_ball_self zero_lt_one⟩

omit [ChartedSpace ℂ Z] in
lemma back_cont (f : Z ≃ₜ DiskSpace) {z : ℂ} (h : z ∈ ball (0:ℂ) 1) :
    ContinuousAt (back f) z := by
  have c : ContinuousOn (back f) (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert f.symm.continuous using 1
    funext t
    simp [domRestrict,back]
  exact c.continuousAt (isOpen_ball.mem_nhds h)

theorem inverse_hol (f : Z ≃ₜ DiskSpace) (d : Hol (fun x => (f x).val) univ)
    (j : OpenPartialHomeomorph Z ℂ) (hj : j ∈ atlas ℂ Z)
    (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) (m : back f z ∈ j.source) :
    AnalyticAt ℂ (j ∘ back f) z := by
  let W := ball (0:ℂ) 1 ∩ back f ⁻¹' j.source
  have o : IsOpen W := (show ContinuousOn (back f) (ball 0 1) from
    fun _ h => (back_cont f h).continuousWithinAt).isOpen_inter_preimage isOpen_ball j.open_source
  let F (w : ℂ) := (f (j.symm w)).val
  have a : DifferentiableOn ℂ (j ∘ back f) W := by
    rintro w ⟨b,t⟩
    have u := j.map_source t
    have q : AnalyticAt ℂ F (j (back f w)) := d j hj _ u (mem_univ _)
    have inj : InjOn F j.target := by
      intro x hx y hy e
      exact j.symm.injOn hx hy (f.injective (Subtype.ext e))
    have n := Surface.SphereQuadratic.derivative_of_injective q
      (j.open_target.mem_nhds u) inj
    have l : ∀ᶠ t in 𝓝 w, F ((j ∘ back f) t) = t := by
      filter_upwards [o.mem_nhds (show w ∈ W from ⟨b,t⟩)] with y hy
      change (f (j.symm (j (back f y)))).val = y
      rw [j.left_inv hy.2,back,dite_eq_left hy.1,f.apply_symm_apply]
    exact (HasDerivAt.of_local_left_inverse ((j.continuousAt t).comp (back_cont f b))
      q.differentiableAt.hasDerivAt n l).differentiableAt.differentiableWithinAt
  exact a.analyticAt (o.mem_nhds ⟨hz,m⟩)
