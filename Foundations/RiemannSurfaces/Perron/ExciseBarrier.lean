/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.ExciseTopology
@[expose] public section


open Topology TopologicalSpace Filter Set Metric Complex
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {Z Y : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [TopologicalSpace Y]
  {i : Z → Y}

lemma tangent_gap {w z : ℂ} (hw : ‖w‖ = 1) (hz : 1 ≤ ‖z‖) (n : z ≠ w) :
    dist w (w/2) < dist z (w/2) := by
  have a := pow_le_pow_left₀ (norm_nonneg w) (hw.le.trans hz) 2
  have b := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr n))
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [dist_eq_norm,dist_eq_norm,div_eq_mul_inv]
  have eq : (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) := by simp
  rw [eq]
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,
    ofReal_re,ofReal_im] at a b ⊢
  linarith

namespace Patch
variable (P : Patch i) [T2Space Z] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Z]

omit [T2Space Z] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Z] in
lemma ret_val {t : P.T} (n : t ∉ P.B) : i (P.ret t) = t.val := by
  obtain ⟨x,hx⟩ := not_not.mp (show ¬ t.val ∉ range i from n)
  simp only [ret,← hx,P.back_i]

omit [T2Space Z] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Z] in
lemma outside_norm {t : P.T} (n : t ∉ P.B) (s : P.ret t ∈ P.e.source) :
    1 ≤ ‖P.e (P.ret t)‖ := by
  by_contra! b
  have h : P.e (P.ret t) ∈ ball (0:ℂ) 1 := by simpa using b
  exact t.property ⟨P.ret t,⟨_,h,P.e.left_inv s⟩,P.ret_val n⟩

theorem exterior (ex : ExteriorCharts i) : ExteriorCharts P.j := by
  intro t ht
  have h : t ∈ (range P.j)ᶜ := ht
  rw [P.boundary] at h
  rcases h with b|a
  · obtain ⟨V,φ,c,o,m,d,n,g,l⟩ := ex t.val b
    refine ⟨Subtype.val ⁻¹' V,φ ∘ Subtype.val,c,o.preimage continuous_subtypeVal,m,
      d.comp continuous_subtypeVal.continuousOn (continuous_subtypeVal.closure_preimage_subset V),
      n,fun w hw ne => g _ (continuous_subtypeVal.closure_preimage_subset V hw)
        (fun e => ne (Subtype.ext e)),?_⟩
    intro j hj z hz
    obtain ⟨x,rfl⟩ := Opens.chart_eq P.neX hj
    let k := chartAt ℂ x.val
    have e := k.subtypeRestr_symm_eqOn P.neX
    have v := k.subtypeRestr_target_subset P.neX hz.1
    have p : i (k.symm z) ∈ V := by rw [e hz.1];exact hz.2
    apply (l k (chart_mem_atlas _ _) z ⟨v,p⟩).congr
    filter_upwards [(k.subtypeRestr P.neX).open_target.mem_nhds hz.1] with w hw
    exact congrArg φ (congrArg i (e hw))
  have := P.compact
  let W := P.Bᶜ ∩ P.ret ⁻¹' P.e.source
  have ow : IsOpen W := P.ret_cont.isOpen_inter_preimage P.bc.isOpen_compl P.e.open_source
  have m : t ∈ W := ⟨fun b => P.dis.le_bot ⟨b,a⟩,(P.preA a).1⟩
  obtain ⟨K,k,c,s⟩ := exists_mem_nhds_isClosed_subset (ow.mem_nhds m)
  let φ := P.e ∘ P.ret
  have sub : closure (interior K) ⊆ W := (closure_minimal interior_subset c).trans s
  have one : ‖φ t‖ = 1 := by simpa only [φ,Function.comp_apply,mem_sphere,dist_zero_right] using (P.preA a).2
  refine ⟨interior K,φ,φ t / 2,isOpen_interior,mem_interior_iff_mem_nhds.mpr k,
    P.e.continuousOn.comp (P.ret_cont.mono (sub.trans inter_subset_left))
      (fun _ hw => (sub hw).2),?_,?_,?_⟩
  · intro r
    have q : φ t = 0 := by linear_combination 2 * r
    simp [q] at one
  · intro y hy n
    have u := sub hy
    apply tangent_gap one (P.outside_norm u.1 u.2)
    intro eq
    have w := P.e.injOn u.2 m.2 eq
    exact n (Subtype.ext ((P.ret_val u.1).symm.trans ((congrArg i w).trans (P.ret_val m.1))))
  intro j hj z hz
  obtain ⟨x,rfl⟩ := Opens.chart_eq P.neX hj
  let l := chartAt ℂ x.val
  have eq := l.subtypeRestr_symm_eqOn P.neX
  have v := l.subtypeRestr_target_subset P.neX hz.1
  have a : l.symm z ∈ P.e.source := by
    rw [eq hz.1,Function.comp_apply,← P.ret_j]
    exact (s (interior_subset hz.2)).2
  apply (change_analytic P.he (chart_mem_atlas ℂ x.val) v a).congr
  filter_upwards [(l.subtypeRestr P.neX).open_target.mem_nhds hz.1] with w hw
  exact congrArg P.e ((eq hw).trans (P.ret_j _).symm)

theorem disk [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] [SecondCountableTopology Z]
    (ex : ExteriorCharts i) :
    ∃ f : Z ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f (P.e.symm 0)).val = 0 ∧
      ∀ j ∈ atlas ℂ Z, ∀ z ∈ ball (0:ℂ) 1, back f z ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) z := by
  have := P.compact
  have := P.connected
  obtain ⟨f,d,z⟩ := P.filling.disk P.border ((P.exterior ex).peaks P.embedding.continuous)
    P.ret P.ret_cont (fun w hw => (P.ret_j (P.E w)).trans (P.ev w hw))
  exact ⟨f,d,z,inverse_hol f d⟩
