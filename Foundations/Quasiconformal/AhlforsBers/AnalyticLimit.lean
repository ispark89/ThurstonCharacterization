/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
/-! # Bounded pointwise limits of scalar holomorphic maps on complex Banach balls

The derivative estimates are in the norm of continuous multilinear maps.
This supplies the Banach-space power series, beyond separate holomorphy.
-/
open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : E → ℂ} {c : E} {R M δ : ℝ}

/-- Iterated Schwarz bounds, allowing an equal loss of radius at each
differentiation. -/
theorem iteratedFDeriv_bound (ha : AnalyticOnNhd ℂ f (ball c R))
    (hb : ∀ y ∈ ball c R, ‖f y‖ ≤ M) (hd : 0 < δ) (n : ℕ) :
    ∀ y : E, dist y c + (n:ℝ)*δ < R →
      ‖iteratedFDeriv ℂ n f y‖ ≤ M * (2/δ)^n := by
  induction n with
  | zero =>
    intro y hy
    rw [norm_iteratedFDeriv_zero, pow_zero,mul_one]
    exact hb y (mem_ball.mpr (by simpa using hy))
  | succ n ih =>
    intro y hy
    have hh (z : E) (hz : z ∈ ball y δ) : dist z c + (n:ℝ)*δ < R := by
      have e := mem_ball.mp hz
      rw [Nat.cast_succ,add_mul,one_mul] at hy
      linarith [dist_triangle z y c]
    have hy' : y ∈ ball y δ := mem_ball_self hd
    have bd : MapsTo (iteratedFDeriv ℂ n f) (ball y δ)
        (closedBall (iteratedFDeriv ℂ n f y) (2*(M*(2/δ)^n))) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      linarith [norm_sub_le (iteratedFDeriv ℂ n f z) (iteratedFDeriv ℂ n f y),
        ih z (hh z hz),ih y (hh y hy')]
    have da : DifferentiableOn ℂ (iteratedFDeriv ℂ n f) (ball y δ) :=
      (ha.iteratedFDeriv n).differentiableOn.mono (fun z hz => mem_ball.mpr (by
        have e := hh z hz
        nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    have h := Complex.norm_fderiv_le_div_of_mapsTo_ball da bd hd
    rw [norm_fderiv_iteratedFDeriv] at h
    exact h.trans_eq (by rw [pow_succ]; ring)

/-- A uniformly bounded pointwise-convergent sequence of holomorphic
functions on a disk has convergent derivatives at its center. -/
theorem exists_tendsto_deriv_of_bounded {u : ℕ → ℂ → ℂ} {r B : ℝ}
    (hr : 0 < r) (d : ∀ n, DifferentiableOn ℂ (u n) (ball 0 r))
    (b : ∀ n z, z ∈ ball 0 r → ‖u n z‖ ≤ B)
    (h : ∀ z ∈ ball 0 r, ∃ v, Tendsto (fun n => u n z) atTop (𝓝 v)) :
    ∃ v, Tendsto (fun n => deriv (u n) 0) atTop (𝓝 v) := by
  let s := r/2
  have sp : 0 < s := half_pos hr
  have sl : s < r := half_lt_self hr
  let v (z : ℂ) := limUnder atTop (fun n => u n z)
  have hlim (z : ℂ) (hz : z ∈ ball 0 r) :
      Tendsto (fun n => u n z) atTop (𝓝 (v z)) := tendsto_nhds_limUnder (h z hz)
  have hc (θ : ℝ) : circleMap 0 s θ ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos sp]
    exact sl
  let k (θ : ℝ) := deriv (circleMap 0 s) θ * ((circleMap 0 s θ - 0)^2)⁻¹
  have ck : Continuous k := by
    simp only [k,deriv_circleMap,sub_zero]
    apply ((continuous_circleMap 0 s).mul continuous_const).mul
    apply ((continuous_circleMap 0 s).pow 2).inv₀
    intro θ
    exact pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [norm_circleMap_zero,abs_of_pos sp]; exact sp.ne'))
  have nk (θ : ℝ) : ‖k θ‖ = s⁻¹ := by
    rw [show k θ = (circleMap 0 s θ * I) * ((circleMap 0 s θ)^2)⁻¹ by simp [k,deriv_circleMap],
      norm_mul,norm_mul,norm_I,mul_one,norm_inv,norm_pow,norm_circleMap_zero,abs_of_pos sp]
    field_simp [sp.ne']
  let m := volume.restrict (Icc 0 (2*Real.pi))
  have hj (n : ℕ) : Continuous (fun θ : ℝ => k θ * u n (circleMap 0 s θ)) :=
    ck.mul ((d n).continuousOn.comp_continuous (continuous_circleMap 0 s) hc)
  have lim := tendsto_integral_of_dominated_convergence (μ := m)
    (fun _ : ℝ => s⁻¹ * B) (fun n => (hj n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (fun θ => by
      rw [norm_mul,nk]; exact mul_le_mul_of_nonneg_left (b n _ (hc θ)) (inv_nonneg.mpr sp.le)))
    (f := fun θ => k θ * v (circleMap 0 s θ))
    (Eventually.of_forall fun θ => (hlim _ (hc θ)).const_mul (k θ))
  have eq (n : ℕ) : deriv (u n) 0 =
      (2*Real.pi*I:ℂ)⁻¹ * ∫ θ : ℝ, k θ * u n (circleMap 0 s θ) ∂m := by
    rw [← cderiv_eq_deriv isOpen_ball (d n) sp (closedBall_subset_ball sl)]
    rw [cderiv,circleIntegral_def_Icc]
    simp only [smul_eq_mul,k,m,mul_assoc]
  exact ⟨_,(lim.const_mul _).congr' (Eventually.of_forall fun n => (eq n).symm)⟩

variable {F : ℕ → E → ℂ} {g : E → ℂ}

/-- Pointwise convergence holds even after evaluation of each iterated
Fréchet derivative on an arbitrary tuple of directions. -/
theorem exists_tendsto_iteratedFDeriv_apply
    (ha : ∀ j, AnalyticOnNhd ℂ (F j) (ball c R))
    (hb : ∀ j y, y ∈ ball c R → ‖F j y‖ ≤ M)
    (hg : ∀ y ∈ ball c R, Tendsto (fun j => F j y) atTop (𝓝 (g y))) (n : ℕ) :
    ∀ y ∈ ball c R, ∀ v : Fin n → E,
      ∃ l, Tendsto (fun j => iteratedFDeriv ℂ n (F j) y v) atTop (𝓝 l) := by
  induction n with
  | zero =>
    intro y hy v
    exact ⟨g y,by simpa using hg y hy⟩
  | succ n ih =>
    intro y hy v
    let d := (R-dist y c)/(2*(n+1))
    have hp : 0 < d := by dsimp [d]; positivity [mem_ball.mp hy]
    let r := d/(1+‖v 0‖)
    have rp : 0 < r := by positivity
    let q (z : ℂ) : E := y+z • v 0
    have bq (z : ℂ) (hz : z ∈ ball 0 r) : dist (q z) c + (n:ℝ)*d < R := by
      have lt := mem_ball_zero_iff.mp hz
      have h1 : ‖z‖ * ‖v 0‖ ≤ d := by
        have h2 := (lt_div_iff₀ (by positivity : 0 < 1+‖v 0‖)).mp lt
        linarith [norm_nonneg z]
      have e : dist (q z) y = ‖z‖ * ‖v 0‖ := by simp [q,dist_eq_norm,norm_smul]
      have ed : d * (2*(n+1):ℝ) = R-dist y c := by dsimp [d]; field_simp
      have ht := dist_triangle (q z) y c
      rw [e] at ht
      nlinarith
    have inq : MapsTo q (ball 0 r) (ball c R) := fun z hz =>
      mem_ball.mpr (by have e := bq z hz; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    let u (j : ℕ) (z : ℂ) := iteratedFDeriv ℂ n (F j) (q z) (Fin.tail v)
    have du (j : ℕ) : DifferentiableOn ℂ (u j) (ball 0 r) := by
      apply DifferentiableOn.comp (g := fun z => iteratedFDeriv ℂ n (F j) z (Fin.tail v))
        (f := q)
      · exact ((ha j).iteratedFDeriv n).differentiableOn.continuousMultilinear_apply_const _
      · exact ((differentiable_const (c := y)).add (differentiable_id.smul_const _)).differentiableOn
      · exact inq
    have bu (j : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) :
        ‖u j z‖ ≤ (M*(2/d)^n)*∏ i, ‖Fin.tail v i‖ :=
      ((iteratedFDeriv ℂ n (F j) (q z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (iteratedFDeriv_bound (ha j) (hb j) hp n _ (bq z hz)) (by positivity))
    obtain ⟨l,hl⟩ := exists_tendsto_deriv_of_bounded rp du bu
      (fun z hz => ih (q z) (inq hz) (Fin.tail v))
    refine ⟨l,hl.congr' (Eventually.of_forall fun j => ?_)⟩
    have df := ((ha j).iteratedFDeriv n y hy).differentiableAt
    have e := (df.iteratedFDeriv_succ_apply_left' (m := v))
    have dg := df.continuousMultilinear_apply_const (Fin.tail v)
    have dq : HasDerivAt q (v 0) 0 := by
      simpa [q] using ((hasDerivAt_id (0:ℂ)).smul_const (v 0)).const_add y
    have q0 : q 0 = y := by simp [q]
    have dg' : HasFDerivAt (fun z => iteratedFDeriv ℂ n (F j) z (Fin.tail v))
        (fderiv ℂ (fun z => iteratedFDeriv ℂ n (F j) z (Fin.tail v)) y) (q 0) := q0.symm ▸ dg.hasFDerivAt
    have hh := dg'.comp_hasDerivAt 0 dq
    exact hh.deriv.trans e.symm


/-- Uniform exponential bounds for the full symmetric Taylor coefficients. -/
def taylorCoefficient (f : E → ℂ) (c : E) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f c

theorem taylorCoefficient_bound (ha : AnalyticOnNhd ℂ f (ball c R))
    (hb : ∀ y ∈ ball c R, ‖f y‖ ≤ M) (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) :
    ‖taylorCoefficient f c n‖ ≤ (M * Real.exp 1) * (2*Real.exp 1/R)^n := by
  let d := R/(n+1:ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hlt : dist c c + (n:ℝ)*d < R := by
    rw [dist_self,zero_add]
    have e : d * (n+1:ℝ) = R := by dsimp [d]; field_simp
    nlinarith
  have b := iteratedFDeriv_bound ha hb hd n c hlt
  have eq : 2/d = (2/R)*(n+1:ℝ) := by
    dsimp [d]; field_simp
  have expo := Real.pow_div_factorial_le_exp (x := (n+1:ℝ)) (by positivity) n
  rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by rw [← Real.exp_natCast_mul,mul_one]] at expo
  change ‖((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f c‖ ≤ _
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (M*(2/d)^n) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = (M*(2/R)^n) * ((n+1:ℝ)^n / n.factorial) := by
      rw [eq,mul_pow]; ring
    _ ≤ (M*(2/R)^n) * (Real.exp 1^n * Real.exp 1) :=
      mul_le_mul_of_nonneg_left expo (by positivity)
    _ = _ := by rw [show 2*Real.exp 1/R = (2/R)*Real.exp 1 by ring,mul_pow]; ring

/-- A pointwise limit of bounded continuous multilinear maps is continuous
multilinear, with the same bound on its operator norm. -/
theorem exists_multilinear_pointwise_limit {n : ℕ}
    (A : ℕ → E [×n]→L[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, ‖A j‖ ≤ B)
    (ht : ∀ v, ∃ l, Tendsto (fun j => A j v) atTop (𝓝 l)) :
    ∃ L : E [×n]→L[ℂ] ℂ, ‖L‖ ≤ B ∧ ∀ v, Tendsto (fun j => A j v) atTop (𝓝 (L v)) := by
  let l (v : Fin n → E) := limUnder atTop (fun j => A j v)
  have lim (v : Fin n → E) : Tendsto (fun j => A j v) atTop (𝓝 (l v)) :=
    tendsto_nhds_limUnder (ht v)
  let L : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => E) ℂ :=
    { toFun := l
      map_update_add' := fun [inst : DecidableEq (Fin n)] v i x y => by
        apply tendsto_nhds_unique (lim _)
        exact ((lim (Function.update v i x)).add (lim (Function.update v i y))).congr'
          (Eventually.of_forall fun j => ((A j).map_update_add v i x y).symm)
      map_update_smul' := fun [inst : DecidableEq (Fin n)] v i a x => by
        apply tendsto_nhds_unique (lim _)
        simpa only [RingHom.id_apply] using
          ((lim (Function.update v i x)).const_smul a).congr'
          (Eventually.of_forall fun j => ((A j).map_update_smul v i a x).symm) }
  have bd (v : Fin n → E) : ‖L v‖ ≤ B * ∏ i, ‖v i‖ := by
    exact le_of_tendsto (lim v).norm (Eventually.of_forall fun j =>
      ((A j).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb j) (by positivity)))
  exact ⟨L.mkContinuous B bd,L.mkContinuous_norm_le hB bd,lim⟩


/-- The Taylor series about c represents an analytic function throughout
any smaller connected ball on which both are analytic. -/
theorem taylorCoefficient_hasSum {ρ : ℝ≥0} (hρ : 0 < ρ) (hρR : (ρ:ℝ) ≤ R)
    (ha : AnalyticOnNhd ℂ f (ball c R))
    (hrad : (ρ:ℝ≥0∞) ≤ (taylorCoefficient f c).radius) {y : E}
    (hy : y ∈ eball (0:E) (ρ:ℝ≥0∞)) :
    HasSum (fun n => taylorCoefficient f c n (fun _ => y)) (f (c+y)) := by
  let p := taylorCoefficient f c
  have hp : HasFPowerSeriesOnBall p.sum p 0 (ρ:ℝ≥0∞) :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hρ) hrad)).mono (by exact_mod_cast hρ) hrad
  have hps : HasFPowerSeriesOnBall (fun x => p.sum (x-c)) p c (ρ:ℝ≥0∞) :=
    by simpa only [zero_add] using hp.comp_sub c
  have he : (fun x => p.sum (x-c)) =ᶠ[𝓝 c] f := by
    obtain ⟨q,r,hq⟩ := ha c (mem_ball_self ((show 0 < (ρ:ℝ) by exact_mod_cast hρ).trans_le hρR))
    filter_upwards [eball_mem_nhds c hq.r_pos] with z hz
    have hz' : z-c ∈ eball (0:E) r := by simpa only [mem_eball,eDist_eq_eNorm_sub,sub_zero] using hz
    have hs := hq.hasSum_iteratedFDeriv hz'
    rw [show c+(z-c)=z by abel] at hs
    exact hs.tsum_eq
  have eball_eq : eball c (ρ:ℝ≥0∞) = ball c (ρ:ℝ) := by
    ext z; rw [mem_eball,mem_ball,edist_dist,ENNReal.ofReal_lt_coe_iff (by positivity)]
  have same := hps.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (ha.mono (by rw [eball_eq]; exact ball_subset_ball hρR))
    (by rw [eball_eq]; exact (convex_ball c _).isPreconnected)
    (mem_eball_self (by exact_mod_cast hρ)) he
  have hs := hp.hasSum hy
  have hy' : c+y ∈ eball c (ρ:ℝ≥0∞) := by
    rw [mem_eball,eDist_eq_eNorm_sub,add_sub_cancel_left]
    rwa [mem_eball,eDist_eq_eNorm_sub,sub_zero] at hy
  rw [← same hy']
  change HasSum (fun n => p n (fun _ => y)) (p.sum (c+y-c))
  rw [add_sub_cancel_left]
  simpa using hs


/-- A locally bounded pointwise limit of holomorphic scalar-valued functions
on a complex normed-space ball is Fréchet analytic at its center. This
uses norm bounds for multilinear Taylor coefficients, not just complex lines. -/
theorem exists_powerSeries_of_bounded_pointwise_limit (hR : 0 < R) (hM : 0 ≤ M)
    (ha : ∀ j, AnalyticOnNhd ℂ (F j) (ball c R))
    (hb : ∀ j y, y ∈ ball c R → ‖F j y‖ ≤ M)
    (hg : ∀ y ∈ ball c R, Tendsto (fun j => F j y) atTop (𝓝 (g y))) :
    ∃ p : FormalMultilinearSeries ℂ E ℂ, HasFPowerSeriesAt g p c ∧
      ∀ n v, Tendsto (fun j => taylorCoefficient (F j) c n v) atTop (𝓝 (p n v)) := by
  let C := M * Real.exp 1
  let D := 2 * Real.exp 1/R
  have c0 : 0 ≤ C := by positivity
  have d0 : 0 < D := by positivity
  let ρ : ℝ≥0 := ⟨D⁻¹,by positivity⟩
  have rp : 0 < ρ := by change 0 < D⁻¹; positivity
  have ri : (ρ:ℝ)*D = 1 := inv_mul_cancel₀ d0.ne'
  have rl : (ρ:ℝ) ≤ R := by
    have e : (ρ:ℝ) = R/(2*Real.exp 1) := by change D⁻¹ = _; dsimp [D]; field_simp
    rw [e,div_le_iff₀ (by positivity : 0 < 2*Real.exp 1)]
    have ex : 1 ≤ Real.exp 1 := by simp
    nlinarith
  have cb (j n : ℕ) : ‖taylorCoefficient (F j) c n‖ ≤ C*D^n :=
    taylorCoefficient_bound (ha j) (hb j) hM hR n
  have pt (n : ℕ) (v : Fin n → E) :
      ∃ l, Tendsto (fun j => taylorCoefficient (F j) c n v) atTop (𝓝 l) := by
    obtain ⟨l,hl⟩ := exists_tendsto_iteratedFDeriv_apply ha hb hg n c (mem_ball_self hR) v
    exact ⟨_,hl.const_smul ((n.factorial:ℂ)⁻¹)⟩
  choose p pb pl using fun n => exists_multilinear_pointwise_limit
    (fun j => taylorCoefficient (F j) c n) (show 0 ≤ C*D^n by positivity)
    (fun j => cb j n) (pt n)
  have rb (q : FormalMultilinearSeries ℂ E ℂ) (b : ∀ n, ‖q n‖ ≤ C*D^n) :
      (ρ:ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_bound C
    intro n
    calc
      _ ≤ (C*D^n)*(ρ:ℝ)^n := mul_le_mul_of_nonneg_right (b n) (by positivity)
      _ = C := by rw [mul_assoc,← mul_pow,mul_comm D,ri,one_pow,mul_one]
  let P : FormalMultilinearSeries ℂ E ℂ := p
  have rad : (ρ:ℝ≥0∞) ≤ P.radius := rb P pb
  have hrp : 0 < (ρ:ℝ≥0∞) := by exact_mod_cast rp
  refine ⟨P, ⟨(ρ:ℝ≥0∞), rad,hrp,?_⟩,pl⟩
  intro y hy
  have hn : ‖y‖ < (ρ:ℝ) := by
    rw [mem_eball,eDist_eq_eNorm_sub,sub_zero,eNorm_eq_nnNorm,ENNReal.coe_lt_coe] at hy
    exact hy
  have ht : D * ‖y‖ < 1 := by
    rw [← ri,mul_comm D]
    exact mul_lt_mul_of_pos_right hn d0
  have bb (j n : ℕ) : ‖taylorCoefficient (F j) c n (fun _ => y)‖ ≤ C*(D*‖y‖)^n := by
    calc
      _ ≤ ‖taylorCoefficient (F j) c n‖ * ‖y‖^n := by
        simpa using (taylorCoefficient (F j) c n).le_opNorm (fun _ => y)
      _ ≤ (C*D^n)*‖y‖^n := mul_le_mul_of_nonneg_right (cb j n) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have summ : Summable (fun n : ℕ => C*(D*‖y‖)^n) :=
    (summable_geometric_of_lt_one (by positivity) ht).mul_left C
  have lim := tendsto_tsum_of_dominated_convergence summ
    (fun n => pl n (fun _ => y)) (Eventually.of_forall bb)
  have repr (j : ℕ) : (∑' n, taylorCoefficient (F j) c n (fun _ => y)) = F j (c+y) :=
    (taylorCoefficient_hasSum rp rl (ha j) (rb _ (cb j)) hy).tsum_eq
  have hcy : c+y ∈ ball c R := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hn.trans_le rl
  have eq := tendsto_nhds_unique (lim.congr' (Eventually.of_forall repr)) (hg (c+y) hcy)
  have ps := (P.hasFPowerSeriesOnBall (hrp.trans_le rad)).hasSum
    (eball_subset_eball rad hy)
  change HasSum (fun n => p n (fun _ => y)) (g (c+y))
  rw [← eq]
  change HasSum (fun n => P n (fun _ => y)) (P.sum y)
  simpa only [zero_add] using ps


theorem analyticAt_of_bounded_pointwise_limit (hR : 0 < R) (hM : 0 ≤ M)
    (ha : ∀ j, AnalyticOnNhd ℂ (F j) (ball c R))
    (hb : ∀ j y, y ∈ ball c R → ‖F j y‖ ≤ M)
    (hg : ∀ y ∈ ball c R, Tendsto (fun j => F j y) atTop (𝓝 (g y))) :
    AnalyticAt ℂ g c := by
  obtain ⟨p,hp,_⟩ := exists_powerSeries_of_bounded_pointwise_limit hR hM ha hb hg
  exact ⟨p,hp⟩

theorem fderiv_apply_tendsto_of_bounded_pointwise_limit (hR : 0 < R) (hM : 0 ≤ M)
    (ha : ∀ j, AnalyticOnNhd ℂ (F j) (ball c R))
    (hb : ∀ j y, y ∈ ball c R → ‖F j y‖ ≤ M)
    (hg : ∀ y ∈ ball c R, Tendsto (fun j => F j y) atTop (𝓝 (g y))) (v : E) :
    Tendsto (fun j => fderiv ℂ (F j) c v) atTop (𝓝 (fderiv ℂ g c v)) := by
  obtain ⟨p,⟨r,hp⟩,lim⟩ := exists_powerSeries_of_bounded_pointwise_limit hR hM ha hb hg
  have e : p 1 (fun _ => v) = fderiv ℂ g c v := by
    simpa [iteratedFDeriv_one_apply] using hp.factorial_smul v 1
  simpa [taylorCoefficient,iteratedFDeriv_one_apply,e] using lim 1 (fun _ => v)

end Quasiconformal.AhlforsBers
end
