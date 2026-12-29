/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Excise
@[expose] public section


open Topology TopologicalSpace Filter Set Metric Complex
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {Z Y : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [TopologicalSpace Y]
  {i : Z → Y}

lemma ring_connected : IsPreconnected ringD := by
  let L (t : ℝ × ℂ) := t.1 • t.2
  have eq : ringD = L '' (Ioo 1 2 ×ˢ sphere (0:ℂ) 1) := by
    ext z
    simp only [ringD,Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_le]
    constructor
    · rintro ⟨h,l⟩
      have n : ‖z‖ ≠ 0 := by linarith
      refine ⟨(‖z‖,‖z‖⁻¹ • z),⟨⟨l,h⟩,?_⟩,smul_inv_smul₀ n z⟩
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg
        (inv_nonneg.mpr (norm_nonneg z)),inv_mul_cancel₀ n]
    rintro ⟨⟨r,w⟩,⟨⟨l,h⟩,m⟩,rfl⟩
    have a : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using m
    change 1 < r at l
    simpa only [L,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < r by linarith),a,mul_one]
      using And.intro h l
  rw [eq]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere
    (by rw [Complex.rank_real_complex];norm_num) (0:ℂ) 1)).image L (by unfold L;fun_prop)

namespace Patch
variable (P : Patch i)

lemma intK : interior P.K ⊆ P.D := by
  intro x h
  obtain ⟨z,m,rfl⟩ := (show x ∈ P.K from interior_subset h)
  have t := P.small m
  have k : z ∈ interior (closedBall (0:ℂ) 1) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [P.e.open_target.mem_nhds t,(P.e.symm.continuousAt t)
      (mem_interior_iff_mem_nhds.mp h)] with w hw a
    obtain ⟨y,b,q⟩ := a
    exact P.e.symm.injOn (P.small b) hw q ▸ b
  rw [interior_closedBall _ one_ne_zero] at k
  exact ⟨z,k,rfl⟩

variable [T2Space Z] [T2Space Y]

lemma dense : DenseRange P.j := by
  intro y
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  let S := (Subtype.val '' range P.j : Set Y)
  change y.val ∈ closure S
  by_contra n
  have op := (isClosed_closure (s := S)).isOpen_compl
  have sub : (closure S)ᶜ ∩ range i ⊆ i '' P.K := by
    rintro _ ⟨h,⟨x,rfl⟩⟩
    by_cases b : x ∈ P.K
    · exact ⟨x,b,rfl⟩
    exact (h (subset_closure (show i x ∈ S from
      ⟨P.j ⟨x,b⟩,mem_range_self _,rfl⟩))).elim
  have all : (closure S)ᶜ ⊆ i '' P.K := by
    intro t ht
    apply (P.kc.image P.h.emb.continuous).isClosed.closure_subset
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp (P.h.dense t)).and_eventually
      (op.eventually_mem ht)).mono (fun w hw => sub ⟨hw.2,hw.1⟩)
  obtain ⟨x,b,a⟩ := all (show y.val ∈ (closure S)ᶜ from n)
  have hx : x ∈ interior P.K := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [P.h.emb.continuous.continuousAt
      (op.mem_nhds (show i x ∈ (closure S)ᶜ by rwa [a]))] with t ht
    obtain ⟨w,h,e⟩ := all ht
    exact P.h.emb.injective e ▸ h
  exact y.property ⟨x,P.intK hx,a⟩

lemma border : Border P.j :=
  ⟨P.embedding,P.dense,P.boundary.symm ▸ (P.neB.mono subset_union_left)⟩

omit [T2Space Y] in
lemma connected [ConnectedSpace Z] : ConnectedSpace P.X := by
  have part (U V : Set Z) (u : IsOpen U) (v : IsOpen V)
      (cover : P.Kᶜ ⊆ U ∪ V) (both : (P.Kᶜ ∩ U).Nonempty) (other : (P.Kᶜ ∩ V).Nonempty) :
      (P.Kᶜ ∩ (U ∩ V)).Nonempty := by
    let W := P.e.symm '' ringD
    have sub : W ⊆ P.Kᶜ := by
      rintro _ ⟨z,h,rfl⟩
      exact P.outside (ringSub h).1 h.2
    have pc : IsPreconnected W := ring_connected.image _ (P.e.continuousOn_symm.mono
      (ringSub.trans (sdiff_subset.trans P.inc)))
    have meet (A B : Set Z) (a : IsOpen A) (b : IsOpen B)
        (s : P.Kᶜ ⊆ A ∪ B) (m : (P.Kᶜ ∩ A).Nonempty) (l : (P.Kᶜ ∩ B).Nonempty)
        (n : ¬(P.Kᶜ ∩ (A ∩ B)).Nonempty) : (W ∩ A).Nonempty := by
      let T := P.e.symm '' ball 0 2
      have op : IsOpen T := P.e.symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans P.inc)
      have oc := P.kc.isClosed.isOpen_compl
      have c : (univ : Set Z) ⊆ (P.Kᶜ ∩ A) ∪ ((P.Kᶜ ∩ B) ∪ T) := by
        intro y _
        by_cases h : y ∈ P.K
        · exact Or.inr (Or.inr (image_mono (closedBall_subset_ball
            (by norm_num : (1:ℝ) < 2)) h))
        exact (s h).elim (fun j => Or.inl ⟨h,j⟩) (fun j => Or.inr (Or.inl ⟨h,j⟩))
      obtain ⟨y,_,⟨h,j⟩,q⟩ := isPreconnected_univ _ _ (oc.inter a)
        ((oc.inter b).union op) c (by simpa using m)
        (by rw [univ_inter]; exact l.mono subset_union_left)
      obtain ⟨z,hz,rfl⟩ := q.resolve_left (fun t => n ⟨y,h,j,t.2⟩)
      exact ⟨_,⟨z,⟨hz,fun t => h ⟨z,t,rfl⟩⟩,rfl⟩,j⟩
    by_contra n
    have h := meet U V u v cover both other n
    have h' := meet V U v u (by rwa [union_comm]) other both (by rwa [inter_comm V U])
    obtain ⟨y,hy,t⟩ := pc U V u v (sub.trans cover) h h'
    exact n ⟨y,sub hy,t⟩
  have q : IsPreconnected (P.Kᶜ : Set Z) := part
  have m := P.neX
  exact isConnected_iff_connectedSpace.mp ⟨⟨m.some.val,m.some.property⟩,q⟩
