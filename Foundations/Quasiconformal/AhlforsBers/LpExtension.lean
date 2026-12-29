/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.NearTwo
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section
/-! # Extend the concrete Beurling multiplier to the full near-two Lᵖ space. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

def commonDomain (p : ℝ≥0∞) : Submodule ℂ (PlaneLp 2) where
  carrier := {f | MemLp f p volume}
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero ℂ 2 volume).symm
  add_mem' := fun hf hg => (hf.add hg).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' := fun c f hf => (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

def commonEmbedding (p : ℝ≥0∞) : commonDomain p →ₗ[ℂ] PlaneLp p where
  toFun f := (show MemLp (⇑f.val) p volume from f.property).toLp (⇑f.val)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(show MemLp (⇑(f+g).val) p volume from (f+g).property).coeFn_toLp,
      f.property.coeFn_toLp,g.property.coeFn_toLp,
      Lp.coeFn_add (f.property.toLp (⇑f.val)) (g.property.toLp (⇑g.val)),
      Lp.coeFn_add f.val g.val] with z e a b c d
    rw [e,c,Pi.add_apply,a,b]
    exact d
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(show MemLp (⇑(c • f).val) p volume from (c • f).property).coeFn_toLp,
      f.property.coeFn_toLp,Lp.coeFn_smul c (f.property.toLp (⇑f.val)),
      Lp.coeFn_smul c f.val] with z e a b d
    change _ = (c • f.property.toLp (⇑f.val) : PlaneLp p) z
    rw [e,b,Pi.smul_apply,a]
    exact d

theorem commonEmbedding_ae (p : ℝ≥0∞) (f : commonDomain p) :
    commonEmbedding p f =ᵐ[volume] (f.val : ℂ → ℂ) := f.property.coeFn_toLp

theorem commonEmbedding_dense (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (commonEmbedding p) := by
  apply (Lp.simpleFunc.dense (E := ℂ) (μ := volume) hp).mono
  intro f hf
  let s : Lp.simpleFunc ℂ p volume := ⟨f,hf⟩
  let S := Lp.simpleFunc.toSimpleFunc s
  have hs : MemLp S 2 volume := (SimpleFunc.memLp_iff (by norm_num : (2:ℝ≥0∞) ≠ ∞)).mpr
    ((SimpleFunc.memLp_iff hp).mp (Lp.simpleFunc.memLp s))
  let F := hs.toLp S
  have hF : MemLp F p volume := (Lp.simpleFunc.memLp s).ae_eq hs.coeFn_toLp.symm
  refine ⟨⟨F,hF⟩,?_⟩
  apply Lp.ext
  exact (commonEmbedding_ae p ⟨F,hF⟩).trans
    (hs.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s))

variable {θ : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal (interpP θ))]

def beurlingCommon (hθ : θ ∈ Ioo (0:ℝ) 1) :
    commonDomain (ENNReal.ofReal (interpP θ)) →ₗ[ℂ] commonDomain (ENNReal.ofReal (interpP θ)) where
  toFun f := ⟨beurlingL2 f.val,beurling_sharp_memLp f.val hθ f.property⟩
  map_add' f g := Subtype.ext (map_add beurlingL2 f.val g.val)
  map_smul' c f := Subtype.ext (map_smul beurlingL2 c f.val)

omit [Fact (1 ≤ ENNReal.ofReal (interpP θ))] in
theorem beurlingCommon_norm (hθ : θ ∈ Ioo (0:ℝ) 1)
    (f : commonDomain (ENNReal.ofReal (interpP θ))) :
    ‖commonEmbedding _ (beurlingCommon hθ f)‖ ≤
      beurlingFourConstant^θ * ‖commonEmbedding _ f‖ := by
  have h := beurling_sharp_eLpNorm f.val hθ f.property
  change eLpNorm (⇑(beurlingCommon hθ f).val) _ volume ≤ _ at h
  rw [← eLpNorm_congr_ae (commonEmbedding_ae _ (beurlingCommon hθ f)),
    ← eLpNorm_congr_ae (commonEmbedding_ae _ f)] at h
  rw [Lp.norm_def,Lp.norm_def]
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg beurlingFourConstant_nonneg _)] at hh
  exact hh

def beurlingLp (hθ : θ ∈ Ioo (0:ℝ) 1) :
    PlaneLp (ENNReal.ofReal (interpP θ)) →L[ℂ] PlaneLp (ENNReal.ofReal (interpP θ)) :=
  ((commonEmbedding _).comp (beurlingCommon hθ)).extendOfNorm (commonEmbedding _)

theorem beurlingLp_agrees (hθ : θ ∈ Ioo (0:ℝ) 1)
    (f : commonDomain (ENNReal.ofReal (interpP θ))) :
    beurlingLp hθ (commonEmbedding _ f) = commonEmbedding _ (beurlingCommon hθ f) :=
  LinearMap.extendOfNorm_eq (commonEmbedding_dense _ ENNReal.ofReal_ne_top)
    ⟨_,beurlingCommon_norm hθ⟩ f

theorem beurlingLp_agrees_ae (hθ : θ ∈ Ioo (0:ℝ) 1)
    (f : commonDomain (ENNReal.ofReal (interpP θ))) :
    beurlingLp hθ (commonEmbedding _ f) =ᵐ[volume] ⇑(beurlingL2 f.val) := by
  rw [beurlingLp_agrees]
  exact commonEmbedding_ae _ (beurlingCommon hθ f)

theorem beurlingLp_norm (hθ : θ ∈ Ioo (0:ℝ) 1) :
    ‖beurlingLp hθ‖ ≤ beurlingFourConstant^θ :=
  LinearMap.opNorm_extendOfNorm_le (commonEmbedding_dense _ ENNReal.ofReal_ne_top)
    (Real.rpow_nonneg beurlingFourConstant_nonneg _) (beurlingCommon_norm hθ)

end Quasiconformal.AhlforsBers
end
