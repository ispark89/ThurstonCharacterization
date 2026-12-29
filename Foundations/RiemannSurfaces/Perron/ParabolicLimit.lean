/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.BlochBound
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

namespace DiskExhaustion
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {p : X}
    (a : DiskExhaustion X p) (e : OpenPartialHomeomorph X ℂ)

def scale (n : ℕ) := deriv ((a.maps n).F ∘ e.symm) 0
def scaled (n : ℕ) (x : X) := (a.maps n).F x / a.scale e n

variable {e} (he : e ∈ atlas ℂ X) (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p)
include he m z

lemma scale_ne (n : ℕ) : a.scale e n ≠ 0 := (a.maps n).deriv_ne he m z

lemma scale_mul {k n : ℕ} (h : k ≤ n) :
    a.scale e n = deriv ((a.maps n).F ∘ (a.maps k).L) 0 * a.scale e k := by
  let f := a.maps k
  let g := a.maps n
  let H := g.F ∘ f.L
  have u : e.symm 0 ∈ a.D k := z.symm ▸ f.center
  have eq : g.F ∘ e.symm =ᶠ[𝓝 0] H ∘ (f.F ∘ e.symm) := by
    filter_upwards [(e.symm.continuousAt m) (f.op.mem_nhds u)] with w hw
    exact congrArg g.F (f.left hw).symm
  have v : (f.F ∘ e.symm) 0 = 0 := by rw [Function.comp_apply,z,f.zero]
  change deriv (g.F ∘ e.symm) 0 = _
  rw [eq.deriv_eq,deriv_comp 0 (show DifferentiableAt ℂ H ((f.F ∘ e.symm) 0) by
    rw [v]; exact (f.transition g (a.mono h) _ (mem_ball_self zero_lt_one)).differentiableAt)
    (f.hol e he _ m u).differentiableAt,v]
  rfl

lemma scaled_bound {k n : ℕ} (h : k ≤ n) {r : ℝ} (pr : 0 < r) (t : r < 1)
    {x : X} (u : x ∈ a.D k) (v : (a.maps k).F x ∈ ball 0 r) :
    ‖a.scaled e n x‖ ≤ Real.exp (distortion r * r) / ‖a.scale e k‖ := by
  let f := a.maps k
  let g := a.maps n
  have i : InjOn (g.F ∘ f.L) (ball 0 1) :=
    fun _ l _ b q => f.right.injOn l b (g.inj (a.mono h (f.inv l)) (a.mono h (f.inv b)) q)
  have w := f.left f.center
  rw [f.zero] at w
  have b := disk_growth (f.transition g (a.mono h)) i
    (by rw [Function.comp_apply,w,g.zero]) pr t v
  change ‖g.F (f.L (f.F x))‖ ≤ _ at b
  rw [f.left u] at b
  have nz := a.scale_ne he m z n
  rw [a.scale_mul he m z h] at nz
  rw [scaled,norm_div,a.scale_mul he m z h,norm_mul]
  apply (div_le_div_of_nonneg_right b (by positivity)).trans
  rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (left_ne_zero_of_mul nz))]

lemma local_bound (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, V ⊆ a.D n ∧ ∀ y ∈ V, ‖a.scaled e n y‖ ≤ M := by
  obtain ⟨k,h⟩ := a.covers x
  obtain ⟨r,l,t⟩ := exists_between (mem_ball_zero_iff.mp ((a.maps k).maps h))
  have pr := lt_of_le_of_lt (norm_nonneg _) l
  have c : ContinuousOn (a.maps k).F (a.D k) := by
    intro y hy
    let j := chartAt ℂ y
    have u : y ∈ j.source := mem_chart_source _ _
    have d := (a.maps k).hol j (chart_mem_atlas _ _) _ (j.map_source u) (by rwa [j.left_inv u])
    apply ContinuousAt.continuousWithinAt
    apply (d.continuousAt.comp (j.continuousAt u)).congr
    filter_upwards [j.open_source.mem_nhds u] with w hw using congrArg _ (j.left_inv hw)
  refine ⟨_,c.isOpen_inter_preimage (a.maps k).op (show IsOpen (ball (0:ℂ) r) from isOpen_ball),⟨h,mem_ball_zero_iff.mpr l⟩,
    _,div_pos (Real.exp_pos (distortion r * r)) (norm_pos_iff.mpr (a.scale_ne he m z k)),?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ⟨fun _ hw => a.mono hn hw.1,fun _ hw => a.scaled_bound he m z hn pr t hw.1 hw.2⟩

variable {g : X → ℂ}

lemma scaled_chart (t : ∀ x, Tendsto (fun n => a.scaled e n x) along (𝓝 (g x)))
    {j : OpenPartialHomeomorph X ℂ} (hj : j ∈ atlas ℂ X) {w : ℂ} (hw : w ∈ j.target) :
    ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧ V ⊆ j.target ∧
      (∀ᶠ n in along, DifferentiableOn ℂ (a.scaled e n ∘ j.symm) V ∧
        MapsTo j.symm V (a.D n)) ∧
      TendstoLocallyUniformlyOn (fun n => a.scaled e n ∘ j.symm) (g ∘ j.symm) along V := by
  obtain ⟨U,o,b,M,p,h⟩ := a.local_bound he m z (j.symm w)
  let V := j.target ∩ j.symm ⁻¹' U
  have v : IsOpen V := j.continuousOn_symm.isOpen_inter_preimage j.open_target o
  have q : ∀ᶠ n in along, DifferentiableOn ℂ (a.scaled e n ∘ j.symm) V ∧
      MapsTo j.symm V (a.D n) := by
    filter_upwards [h.filter_mono along_le] with n hn
    exact ⟨fun t ht => (((a.maps n).hol j hj t ht.1 (hn.1 ht.2)).differentiableAt.div_const
      (a.scale e n)).differentiableWithinAt,fun _ ht => hn.1 ht.2⟩
  refine ⟨V,v,⟨hw,b⟩,inter_subset_left,q,normal_limit v p ?_ (fun _ _ => t _)⟩
  filter_upwards [q,h.filter_mono along_le] with n hn l
  exact ⟨hn.1,fun _ ht => l.2 _ ht.2⟩
lemma scaled_hol (t : ∀ x, Tendsto (fun n => a.scaled e n x) along (𝓝 (g x))) :
    Hol g univ := by
  intro j hj w mw _
  obtain ⟨V,o,b,_,d,l⟩ := a.scaled_chart he m z t hj mw
  exact (l.differentiableOn (d.mono fun _ h => h.1) o).analyticAt (o.mem_nhds b)

lemma scaled_inj [T2Space X] [PreconnectedSpace X]
    (t : ∀ x, Tendsto (fun n => a.scaled e n x) along (𝓝 (g x)))
    (nc : ¬ ∀ x y, g x = g y) : Function.Injective g := by
  intro x y eq
  by_contra n
  let j := chartAt ℂ x
  have hj := chart_mem_atlas ℂ x
  have mx : x ∈ j.source := mem_chart_source _ _
  obtain ⟨V,o,b,s,d,l⟩ := a.scaled_chart he m z t hj (j.map_source mx)
  let W := V ∩ j.symm ⁻¹' {y}ᶜ
  have ow : IsOpen W := (j.continuousOn_symm.mono s).isOpen_inter_preimage o isOpen_compl_singleton
  have u : j x ∈ W := ⟨b,by simpa only [mem_preimage,j.left_inv mx,mem_compl_iff,mem_singleton_iff]⟩
  apply omit_limit ow (d.mono fun _ h => h.1.mono inter_subset_left) (l.mono inter_subset_left)
    u ((a.scaled_hol he m z t).not_flat nc hj mx) (v := fun k => a.scaled e k y)
  · rw [Function.comp_apply,j.left_inv mx,eq]; exact t y

  filter_upwards [d,a.eventually_mem y] with k hk hy
  exact fun _ hw q => hw.2 ((a.maps k).inj (hk.2 hw.1) hy ((div_left_inj₀ (a.scale_ne he m z k)).mp q))

include a in
theorem planar_embedding [T2Space X] [PreconnectedSpace X] :
    ∃ g : X → ℂ, Hol g univ ∧ Function.Injective g ∧ g p = 0 ∧ ¬ ∀ x y, g x = g y := by
  have b (x : X) (_ : x ∈ (univ : Set X)) : ∃ M, ∀ᶠ n in atTop, ‖a.scaled e n x‖ ≤ M := by
    obtain ⟨_,_,u,M,_,l⟩ := a.local_bound he m z x
    exact ⟨M,l.mono fun _ h => h.2 x u⟩
  obtain ⟨g,t⟩ := bounded_cluster b
  have l x := t x (mem_univ _)
  obtain ⟨V,o,u,_,d,h⟩ := a.scaled_chart he m z l he m
  have nd : deriv (g ∘ e.symm) 0 = 1 := by
    apply tendsto_nhds_unique ((h.deriv (d.mono fun _ w => w.1) o).tendsto_at u)
    apply tendsto_const_nhds.congr'
    exact .of_forall fun n => by
      change 1 = deriv (fun w => ((a.maps n).F ∘ e.symm) w / a.scale e n) 0
      rw [deriv_div_const]
      exact (div_self (a.scale_ne he m z n)).symm
  have nc : ¬ ∀ x y, g x = g y := by
    intro q
    rw [show g ∘ e.symm = fun _ => g p from funext fun _ => q _ _,deriv_const'] at nd
    exact zero_ne_one nd
  refine ⟨g,a.scaled_hol he m z l,a.scaled_inj he m z l nc,?_,nc⟩
  apply tendsto_nhds_unique (l p)
  simp only [scaled,DiskMap.zero,zero_div]
  exact tendsto_const_nhds
end DiskExhaustion
end Uniformization.Perron
