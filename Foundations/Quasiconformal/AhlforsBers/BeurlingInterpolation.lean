/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.BeurlingL2
public import Foundations.Quasiconformal.AhlforsBers.Interpolation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
/-! # Apply finite-form interpolation to the actual L² Beurling operator

The matrices here are not arbitrary approximating matrices: their
entries are the exact bilinear pairings of the Fourier multiplier
on indicators of disjoint measurable sets. -/
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers

structure FiniteAtoms (ι : Type*) where
  atom : ι → Set ℂ
  measurable : ∀ i, MeasurableSet (atom i)
  finite : ∀ i, (volume : Measure ℂ) (atom i) ≠ ∞
  disjoint : Pairwise (fun i j => Disjoint (atom i) (atom j))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def FiniteAtoms.weight (P : FiniteAtoms ι) (i : ι) : ℝ := volume.real (P.atom i)

def FiniteAtoms.basis (P : FiniteAtoms ι) (i : ι) : PlaneLp 2 :=
  indicatorConstLp 2 (P.measurable i) (P.finite i) (1:ℂ)

def FiniteAtoms.vector (P : FiniteAtoms ι) (x : ι → ℂ) : PlaneLp 2 :=
  ∑ i, x i • P.basis i

omit [Fintype ι] in
theorem FiniteAtoms.basis_ae (P : FiniteAtoms ι) (i : ι) :
    P.basis i =ᵐ[volume] (P.atom i).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

theorem FiniteAtoms.vector_ae (P : FiniteAtoms ι) (x : ι → ℂ) :
    P.vector x =ᵐ[volume] fun z => ∑ i, (P.atom i).indicator (fun _ => x i) z := by
  classical
  unfold FiniteAtoms.vector
  have a : ∀ᵐ z : ℂ, ∀ i : ι, P.basis i z = (P.atom i).indicator (fun _ => (1:ℂ)) z :=
    eventually_all.2 P.basis_ae
  have b : ∀ᵐ z : ℂ, ∀ i : ι, (x i • P.basis i : PlaneLp 2) z = x i * P.basis i z :=
    eventually_all.2 fun i => Lp.coeFn_smul (x i) (P.basis i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => x i • P.basis i),a,b] with z e u v
  rw [e,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [v i,u i]
  by_cases h : z ∈ P.atom i
  · simp [h]
  · simp [h]

private theorem FiniteAtoms.moment_pointwise (P : FiniteAtoms ι) (x : ι → ℂ) (z : ℂ) :
    ‖∑ i, (P.atom i).indicator (fun _ => x i) z‖^2 =
      ∑ i, (P.atom i).indicator (fun _ => ‖x i‖^2) z := by
  classical
  by_cases hz : ∃ i, z ∈ P.atom i
  · obtain ⟨i,hi⟩ := hz
    have no (j : ι) (hj : j ≠ i) : z ∉ P.atom j := by
      intro h
      exact Set.disjoint_left.mp (P.disjoint hj) h hi
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      simp [no j hj]
    · simp
    · intro j _ hj
      simp [no j hj]
    · simp
  · push Not at hz
    simp [hz]

/-- Exact weighted L² norm on a disjoint finite measurable partition. -/
theorem FiniteAtoms.vector_norm_sq (P : FiniteAtoms ι) (x : ι → ℂ) :
    ‖P.vector x‖^2 = weightedMoment P.weight 2 x := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
  have e : (∫ z : ℂ, inner ℂ (P.vector x z) (P.vector x z)) =
      ∫ z : ℂ, (↑(∑ i, (P.atom i).indicator (fun _ => ‖x i‖^2) z) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [P.vector_ae x] with z hz
    have eq : inner ℂ (P.vector x z) (P.vector x z) = (‖P.vector x z‖^2:ℝ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [eq,hz,P.moment_pointwise]
  rw [e,integral_complex_ofReal]
  change (∫ z : ℂ, ∑ i, (P.atom i).indicator (fun _ => ‖x i‖^2) z) = _
  rw [integral_finsetSum]
  · unfold weightedMoment FiniteAtoms.weight
    simp only [integral_indicator_const _ (P.measurable _),smul_eq_mul,Real.rpow_two]
  · intro i _
    apply (integrable_indicator_iff (P.measurable i)).mpr
    exact integrableOn_const (P.finite i)

def bilinearL2 : PlaneLp 2 →L[ℂ] PlaneLp 2 →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2

def beurlingMatrix (P : FiniteAtoms ι) (Q : FiniteAtoms κ) (i : ι) (j : κ) : ℂ :=
  bilinearL2 (beurlingL2 (P.basis i)) (Q.basis j)

theorem beurlingMatrix_form (P : FiniteAtoms ι) (Q : FiniteAtoms κ)
    (x : ι → ℂ) (y : κ → ℂ) :
    matrixForm (beurlingMatrix P Q) x y =
      bilinearL2 (beurlingL2 (P.vector x)) (Q.vector y) := by
  classical
  unfold matrixForm beurlingMatrix FiniteAtoms.vector
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The genuine L² isometry supplies the endpoint bound in Riesz
convexity, for every pair of finite partitions, with constant one. -/
theorem beurlingMatrix_L2_bound (P : FiniteAtoms ι) (Q : FiniteAtoms κ)
    (x : ι → ℂ) (y : κ → ℂ)
    (hx : weightedMoment P.weight 2 x ≤ 1)
    (hy : weightedMoment Q.weight 2 y ≤ 1) :
    ‖matrixForm (beurlingMatrix P Q) x y‖ ≤ 1 := by
  rw [beurlingMatrix_form]
  have u : ‖P.vector x‖ ≤ 1 := by nlinarith [(P.vector_norm_sq x).trans_le hx]
  have v : ‖Q.vector y‖ ≤ 1 := by nlinarith [(Q.vector_norm_sq y).trans_le hy]
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖beurlingL2 (P.vector x)‖ * ‖Q.vector y‖ :=
      (ContinuousLinearMap.mul ℂ ℂ).norm_lpPairing_apply_apply_le _ _
    _ ≤ 1 := by
      rw [beurlingL2_norm]
      have mle := mul_le_mul (ContinuousLinearMap.opNorm_mul_le ℂ ℂ) u
        (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have mle' := mul_le_mul mle v (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1*1)
      simpa using mle' 

/-- The interpolated exponents between 2 and 4, with the dual exponent
between 2 and 4/3. -/
def interpP (θ : ℝ) : ℝ := 4 / (2-θ)
def interpQ (θ : ℝ) : ℝ := 4 / (2+θ)

/-- An L⁴ endpoint estimate on these exact finite test matrices suffices
to obtain the near-two bound on the same matrices, with constant C^θ. -/
theorem beurlingMatrix_interpolate (P : FiniteAtoms ι) (Q : FiniteAtoms κ)
    {θ C : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (H : ∀ x y, weightedMoment P.weight 4 x ≤ 1 →
      weightedMoment Q.weight (4/3) y ≤ 1 →
      ‖matrixForm (beurlingMatrix P Q) x y‖ ≤ C)
    (x : ι → ℂ) (y : κ → ℂ)
    (hx : weightedMoment P.weight (interpP θ) x ≤ 1)
    (hy : weightedMoment Q.weight (interpQ θ) y ≤ 1) :
    ‖matrixForm (beurlingMatrix P Q) x y‖ ≤ C ^ θ := by
  have hp : 0 < 2-θ := by linarith [hθ.2]
  have hq : 0 < 2+θ := by linarith [hθ.1]
  have ep : interpP θ*((1-θ)/2+θ/4)=1 := by
    unfold interpP
    field_simp
    ring
  have eq : interpQ θ*((1-θ)/2+θ/(4/3))=1 := by
    unfold interpQ
    field_simp
    ring
  have v := matrixForm_interpolate (beurlingMatrix P Q) P.weight Q.weight
    (p := interpP θ) (p₀ := 2) (p₁ := 4) (q := interpQ θ) (q₀ := 2) (q₁ := 4/3)
    (M₀ := 1) (M₁ := C) (by unfold interpP; positivity) (by norm_num) (by norm_num)
    (by unfold interpQ; positivity) (by norm_num) (by norm_num)
    hθ ep eq (beurlingMatrix_L2_bound P Q) H x y hx hy
  simpa using v

/-- For each distortion parameter k<1 and any finite positive endpoint
constant C, one can choose θ>0, hence pθ>2, with k C^θ < 1. -/
theorem exists_interp_contraction (k C : ℝ) (hk : k < 1) (hC : 0 < C) :
    ∃ θ : ℝ, θ ∈ Ioo 0 1 ∧ 2 < interpP θ ∧ k*C^θ < 1 := by
  have ct : ContinuousAt (fun θ : ℝ => k*C^θ) 0 :=
    (continuous_const.mul (Real.continuous_const_rpow hC.ne')).continuousAt
  have ev : ∀ᶠ θ in 𝓝 (0:ℝ), k*C^θ < 1 :=
    ct.eventually (gt_mem_nhds (by simpa using hk))
  have ev' : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ < 1 ∧ k*C^θ < 1 :=
    ((gt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds).and
      (ev.filter_mono nhdsWithin_le_nhds)
  have epos : ∀ᶠ θ in 𝓝[>] (0:ℝ), 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ,hθ,h₁,hkθ⟩ := (epos.and ev').exists
  have hpos : 0 < θ := hθ
  refine ⟨θ,⟨hpos,h₁⟩,?_,hkθ⟩
  unfold interpP
  rw [lt_div_iff₀ (by linarith)]
  linarith

end Quasiconformal.AhlforsBers
end
