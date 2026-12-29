/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.PhaseCover
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section


open Filter Topology Set Metric Complex InnerProductSpace Real
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {e : OpenPartialHomeomorph X ℂ} {p : X} {G : X → ℝ} {R : ℝ}

def Hol (f : X → ℂ) (U : Set X) : Prop :=
  ∀ j ∈ atlas ℂ X, ∀ t ∈ j.target, j.symm t ∈ U → AnalyticAt ℂ (f ∘ j.symm) t

lemma hol_patch {f : ℂ → ℂ} {D : Set ℂ} (he : e ∈ atlas ℂ X)
    (s : D ⊆ e.target) (d : AnalyticOnNhd ℂ f D) :
    Hol (f ∘ e) (e.symm '' D) := by
  rintro j hj t ht ⟨w,hw,b⟩
  have m : j.symm t ∈ e.source := b ▸ e.map_target (s hw)
  have a : e (j.symm t) ∈ D := by rwa [← b,e.right_inv (s hw)]
  exact AnalyticAt.comp (f := e ∘ j.symm) (d _ a) (change_analytic he hj ht m)

omit [IsManifold 𝓘(ℂ) ω X] in
lemma hol_ratio {f g : X → ℂ} {U V : Set X} (ou : IsOpen U) (ov : IsOpen V)
    (a : Hol f U) (b : Hol g V) (n : g p ≠ 0) (hp : p ∈ U) (hq : p ∈ V)
    (h : ∀ y ∈ U ∩ V, ‖f y‖ = ‖g y‖) :
    ∀ᶠ y in 𝓝 p, f y / g y = f p / g p := by
  let j := chartAt ℂ p
  have m : p ∈ j.source := mem_chart_source ℂ p
  have t : j ∈ atlas ℂ X := chart_mem_atlas ℂ p
  have u := j.map_source m
  have l := j.left_inv m
  have e : ∀ᶠ w in 𝓝 (j p), ‖(f ∘ j.symm) w‖ = ‖(g ∘ j.symm) w‖ :=
    ((j.symm.continuousAt u).eventually ((ou.inter ov).eventually_mem
      (show j.symm (j p) ∈ U ∩ V by rw [l];exact ⟨hp,hq⟩))).mono fun _ hy => h _ hy
  obtain ⟨ξ,⟨_,q⟩,_⟩ := rotation (a j t _ u (by rwa [l])) (b j t _ u (by rwa [l]))
    (by simpa only [Function.comp_apply,l] using n) e
  have r := q.self_of_nhds
  simp only [Function.comp_apply,l] at r
  have nz := (b j t _ u (by rwa [l])).continuousAt.eventually_ne
    (show (g ∘ j.symm) (j p) ≠ 0 by simpa only [Function.comp_apply,l] using n)
  filter_upwards [(j.continuousAt m).eventually (q.and nz),j.open_source.mem_nhds m] with y hy s
  simp only [Function.comp_apply,j.left_inv s] at hy
  rw [(div_eq_iff hy.2).mpr hy.1,(div_eq_iff n).mpr r]

variable [T2Space X]

theorem green_branches (he : e ∈ atlas ℂ X) (rp : 0 < R) (s : ball 0 R ⊆ e.target)
    (d : HarmonicOff G (e.symm 0)) (reg : HarmonicOnNhd ((G ∘ e.symm) + pole 0) (ball 0 R)) :
    ∃ a : Branches X (e.symm 0), (∀ x, Hol (a.f x) (a.U x)) ∧
      (∀ x y, y ∈ a.U x → y ≠ e.symm 0 → ‖a.f x y‖ = Real.exp (-G y)) ∧
      a.f (e.symm 0) (e.symm 0) = 0 ∧
      ‖deriv (a.f (e.symm 0) ∘ e.symm) 0‖ = Real.exp (-G (e.symm 0)) := by
  let p := e.symm 0
  have local_data (x : X) : ∃ (U : Set X) (f : X → ℂ), IsOpen U ∧ x ∈ U ∧
      (p ∈ U → x = p) ∧ Hol f U ∧
      (∀ y ∈ U, y ≠ p → ‖f y‖ = Real.exp (-G y)) ∧
      (x = p → f p = 0 ∧ ‖deriv (f ∘ e.symm) 0‖ = Real.exp (-G p)) := by
    by_cases n : x = p
    · subst x
      obtain ⟨F,a,z,b,_,_,q⟩ := pole_map rp reg
      have h := mem_ball_self (x := (0:ℂ)) rp
      refine ⟨_,F ∘ e,e.symm.isOpen_image_of_subset_source isOpen_ball s,⟨0,h,rfl⟩,
        fun _ => rfl,hol_patch he s a,?_,?_⟩
      · rintro _ ⟨w,hw,rfl⟩ m
        rw [Function.comp_apply,e.right_inv (s hw)]
        exact q w hw (fun k => m (congrArg e.symm k))
      intro _
      have eq : ((F ∘ e) ∘ e.symm) =ᶠ[𝓝 0] F := by
        filter_upwards [ball_mem_nhds _ rp] with w hw
        simp only [Function.comp_apply,e.right_inv (s hw)]
      exact ⟨eq.self_of_nhds.trans z,by rw [eq.deriv_eq];exact b⟩
    let j := chartAt ℂ x
    have hj : j ∈ atlas ℂ X := chart_mem_atlas ℂ x
    have m : x ∈ j.source := mem_chart_source ℂ x
    let W := j.target ∩ j.symm ⁻¹' ({p}ᶜ)
    have op : IsOpen W := j.continuousOn_symm.isOpen_inter_preimage j.open_target
      isClosed_singleton.isOpen_compl
    have hx : j x ∈ W := ⟨j.map_source m,by simpa [j.left_inv m] using n⟩
    obtain ⟨r,t,i⟩ := Metric.isOpen_iff.mp op _ hx
    have v := i.trans (inter_subset_left (t := j.symm ⁻¹' ({p}ᶜ)))
    obtain ⟨F,a,q⟩ := local_factor (G := G ∘ j.symm) (c := j x) (R := r)
      (fun w hw => d j hj w (i hw).1 (i hw).2)
    refine ⟨_,F ∘ j,j.symm.isOpen_image_of_subset_source isOpen_ball v,
      ⟨_,mem_ball_self t,j.left_inv m⟩,?_,hol_patch hj v a,?_,fun h => (n h).elim⟩
    · rintro ⟨w,hw,k⟩
      exact ((i hw).2 k).elim
    rintro _ ⟨w,hw,rfl⟩ _
    rw [Function.comp_apply,j.right_inv (v hw)]
    exact q w hw
  choose U f o m l a b q using local_data
  have nz (x y) (h : y ∈ U x) (n : y ≠ p) : f x y ≠ 0 :=
    norm_pos_iff.mp (by rw [b x y h n]; exact Real.exp_pos _)
  have eq (x y t) (u : t ∈ U x) (v : t ∈ U y) : ‖f x t‖ = ‖f y t‖ := by
    by_cases n : t = p
    · subst t; rw [l x u,l y v]
    rw [b x t u n,b y t v n]
  exact ⟨⟨U,f,o,m,l,nz,eq,fun x y t h k n =>
    hol_ratio (o x) (o y) (a x) (a y) (nz y t k n) h k (fun w hw => eq x y w hw.1 hw.2)⟩,
    a,b,q p rfl⟩

theorem develop [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (he : e ∈ atlas ℂ X) (rp : 0 < R) (s : ball 0 R ⊆ e.target)
    (d : HarmonicOff G (e.symm 0)) (reg : HarmonicOnNhd ((G ∘ e.symm) + pole 0) (ball 0 R)) :
    ∃ F : X → ℂ, Hol F univ ∧ F (e.symm 0) = 0 ∧
      ‖deriv (F ∘ e.symm) 0‖ = Real.exp (-G (e.symm 0)) ∧
      ∀ y ≠ e.symm 0, ‖F y‖ = Real.exp (-G y) := by
  obtain ⟨a,h,b,z,l⟩ := green_branches he rp s d reg
  obtain ⟨F,q⟩ := a.global
  obtain ⟨ξ,t⟩ := q (e.symm 0)
  refine ⟨F,?_,by rw [t.self_of_nhds,z,mul_zero],?_,?_⟩
  · intro j hj w hw _
    obtain ⟨v,m⟩ := q (j.symm w)
    have an := h _ j hj w hw (a.mem _)
    apply (analyticAt_const (v := v.val) |>.mul an).congr
    filter_upwards [(j.symm.continuousAt hw).eventually m] with y hy
    exact hy.symm
  · have u := s (mem_ball_self rp)
    have eq : (F ∘ e.symm) =ᶠ[𝓝 0] (fun z => ξ.val * (a.f (e.symm 0) ∘ e.symm) z) :=
      (e.symm.continuousAt u).eventually t
    have an := h _ e he 0 u (a.mem _)
    rw [eq.deriv_eq,deriv_const_mul _ an.differentiableAt,norm_mul,ξ.unit,one_mul,l]
  intro y n
  obtain ⟨v,m⟩ := q y
  rw [m.self_of_nhds,norm_mul,v.unit,one_mul,b y y (a.mem _) n]

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] in
lemma Hol.cont {F : X → ℂ} (a : Hol F univ) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  let j := chartAt ℂ x
  have m : x ∈ j.source := mem_chart_source ℂ x
  have t := (a j (chart_mem_atlas ℂ x) _ (j.map_source m) (mem_univ _)).continuousAt
  apply (t.comp (j.continuousAt m)).congr
  filter_upwards [j.open_source.mem_nhds m] with y hy
  simp only [Function.comp_apply,j.left_inv hy]
