/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPuncture
public import Foundations.SurfaceTopology.Covering.Peripheral

/-!
# The two-chart sphere criterion

Compress the compact complement of one chart inside the other one.
Brown's increasing union argument then identifies the punctured space
with the plane. This proof has no simple connectivity hypothesis.
-/
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Metric
noncomputable section
namespace Surface.Epstein
open Surface.Curves
open Peripheral

theorem radial_scale {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) :
    ∃ g : ℂ ≃ₜ ℂ, ∀ z, g z = scale R b z := by
  have pos : 0 < 1 + b*R := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb hR.le)
  let c := -b / (1+b*R)
  have pc : 0 < 1 + c*R := by
    unfold c
    field_simp
    ring_nf
    exact one_pos
  have hc : c + b + b*c*R = 0 := by
    unfold c
    field_simp
    ring
  have hc' : b + c + c*b*R = 0 := by rw [add_comm b c, mul_comm c b]; exact hc
  have cont {a : ℝ} (p : 0 < 1+a*R) : Continuous (scale R a) := by
    have h : Continuous (den R a) := by unfold den; fun_prop
    exact (h.inv₀ (fun z => (den_pos p z).ne')).smul continuous_id
  exact ⟨⟨⟨scale R b,scale R c,scale_inv pos hc,scale_inv pc hc'⟩,cont pos,cont pc⟩,fun _ => rfl⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem shrink_in_chart {f : ℂ → X} (hf : IsOpenEmbedding f)
    {K : Set X} (ck : IsCompact K) (sub : K ⊆ range f) {V : Set X} (v : V ∈ 𝓝 (f 0)) :
    ∃ h : X ≃ₜ X, h (f 0) = f 0 ∧ MapsTo h K V := by
  have c : IsCompact (f ⁻¹' K) := hf.isEmbedding.isCompact_iff.mpr
    (by rw [image_preimage_eq_of_subset sub]; exact ck)
  obtain ⟨r,hr⟩ := c.isBounded.subset_ball 0
  obtain ⟨ε,hε,s⟩ := Metric.mem_nhds_iff.mp (hf.continuous.continuousAt.preimage_mem_nhds v)
  let R := max r 0 + 1
  have hR : 0 < R := by unfold R; linarith [le_max_right r (0:ℝ)]
  let b := R / ε
  have hb : 0 ≤ b := (div_pos hR hε).le
  have pos := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb hR.le)
  obtain ⟨g,ge⟩ := radial_scale hR hb
  let φ := (hf.toOpenPartialHomeomorph f).symm
  obtain ⟨h,eq,_⟩ := lift_ball_homeomorphism φ
    (show closedBall (0:ℂ) R ⊆ φ.target from subset_univ _) g
    (fun z hz => (ge z).trans (scale_fix _ (by simpa [mem_ball] using hz)))
  have step (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : h (f z) = f (scale R b z) :=
    (eq z hz).trans (congrArg f (ge z))
  refine ⟨h,by rw [step 0 (mem_closedBall_self hR.le)]; simp [scale],?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := sub hx
  have sm := mem_ball_zero_iff.mp (hr (show z ∈ f ⁻¹' K from hx))
  have bound : ‖z‖ + 1 ≤ R := add_le_add_left (sm.le.trans (le_max_left _ _)) _
  rw [step z (mem_closedBall_zero_iff.mpr (by linarith))]
  apply s
  rw [mem_ball,dist_zero_right,scale_norm pos,div_lt_iff₀ (den_pos pos z)]
  have est : 1 + b ≤ den R b z :=
    add_le_add_right (le_mul_of_one_le_right hb ((show 1 ≤ R - ‖z‖ by linarith).trans
      (le_max_right _ _))) _
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left est hε.le)
  rw [mul_add,mul_one,show ε * b = R by unfold b; field_simp]
  linarith

theorem sphere_of_two_charts [ChartedSpace Plane X] [CompactSpace X]
    {f g : ℂ → X} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (cover : range f ∪ range g = univ) : Nonempty (X ≃ₜ OnePoint ℂ) := by
  have ne : range g ≠ univ := by
    intro h
    have k := hg.isEmbedding.isCompact_iff (s:=univ)
    rw [image_univ,h] at k
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) (isCompact_univ_iff.mp (k.mpr isCompact_univ))
  have sub : (range g)ᶜ ⊆ range f := fun x hx =>
    (show x ∈ range f ∪ range g by rw [cover]; trivial).resolve_right hx
  obtain ⟨x,nx⟩ := nonempty_compl.mpr ne
  obtain ⟨a,rfl⟩ := sub nx
  let e := Homeomorph.addRight a
  have ef := hf.comp e.isOpenEmbedding
  have fc : (f ∘ e) 0 = f a := by simp [e]
  apply sphere_of_engulfsOff (x:=f a)
  intro K ck out
  obtain ⟨h,fix,m⟩ := shrink_in_chart ef hg.isOpen_range.isClosed_compl.isCompact
    (by rw [range_comp,e.surjective.range_eq,image_univ]; exact sub)
    (V:=Kᶜ) (by rw [fc]; exact ck.isClosed.isOpen_compl.mem_nhds out)
  rw [fc] at fix
  refine ⟨_,h.isOpenEmbedding.comp hg,?_,?_⟩
  · intro y hy
    have hy' : h.symm y ∈ range g := by
      by_contra n
      exact m (show h.symm y ∈ (range g)ᶜ from n) (by simpa using hy)
    obtain ⟨z,hz⟩ := hy'
    exact ⟨z,(h.toEquiv.eq_symm_apply).mp hz⟩
  · rintro ⟨z,hz⟩
    exact nx ⟨z,h.injective (hz.trans fix.symm)⟩

end Surface.Epstein
end
