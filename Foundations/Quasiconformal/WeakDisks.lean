/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-! # From scalar disk tests to holomorphy in a Banach space

Two applications of Schwarz give a uniform slope estimate. For each line
this makes the vector slopes Cauchy. A mixed difference estimate gives
additivity, and the same slope estimate gives a quadratic remainder.
Neither continuity in the parameter nor a vector derivative is assumed.
-/

open Set Filter Metric Topology
noncomputable section
namespace Surface.WeakDisks
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ F] in
private theorem estimate {g : ℂ → F} {R : ℝ} 
    (bd : ∀ u, ‖g u‖ ≤ 1) :
    MapsTo g (ball 0 R) (closedBall (g 0) 2) := by
  intro z _
  rw [mem_closedBall, dist_eq_norm]
  simpa only [one_add_one_eq_two] using norm_sub_le_of_le (bd z) (bd 0)

theorem slope_estimate [CompleteSpace F] {g : ℂ → F} {R : ℝ} (pos : 0 < R)
    (hol : DifferentiableOn ℂ g (ball 0 R)) (bd : ∀ u, ‖g u‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball 0 R) (nz : z ≠ 0) :
    dist (z⁻¹ • (g z - g 0)) (deriv g 0) ≤ (2 / R + 2 / R) / R * ‖z‖ := by
  have mp := estimate (R := R) bd
  have norm (w : ℂ) (hw : w ∈ ball 0 R) : ‖dslope g 0 w‖ ≤ 2 / R := by
    by_cases e : w = 0
    · rw [e,dslope_same]
      exact Complex.norm_deriv_le_div_of_mapsTo_ball hol mp pos
    rw [dslope_of_ne g e,slope_def_module,sub_zero,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr e)]
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hol mp hw
    rwa [dist_zero_right,dist_eq_norm,mul_comm] at h
  have mp' : MapsTo (dslope g 0) (ball 0 R)
      (closedBall (dslope g 0 0) (2 / R + 2 / R)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact norm_sub_le_of_le (norm w hw) (norm _ (mem_ball_self pos))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((Complex.differentiableOn_dslope (ball_mem_nhds _ pos)).mpr hol) mp' hz
  rwa [dist_zero_right,dslope_same,dslope_of_ne g nz,slope_def_module,sub_zero] at h

/-- A set of scalar probes suffices when its unit functionals detect the norm. -/
def Norming (D : Set (F →L[ℂ] ℂ)) : Prop :=
  (∀ L ∈ D, ‖L‖ ≤ 1) ∧
    ∀ z : F, ∀ c : ℝ, 0 ≤ c → (∀ L ∈ D, ‖L z‖ ≤ c) → ‖z‖ ≤ c

private theorem strong_disk [CompleteSpace F] {D : Set (F →L[ℂ] ℂ)} (nd : Norming D)
    {g : ℂ → F} {R : ℝ} (pos : 0 < R)
    (hol : ∀ L ∈ D, DifferentiableOn ℂ (L ∘ g) (ball 0 R))
    (bd : ∀ u, ‖g u‖ ≤ 1) : DifferentiableAt ℂ g 0 := by
  let q (t : ℂ) := t⁻¹ • (g t - g 0)
  let C := (2 / R + 2 / R) / R
  have close (t : ℂ) (ht : t ∈ ball 0 R) (nt : t ≠ 0) (L) (hL : L ∈ D) :
      dist (L (q t)) (deriv (L ∘ g) 0) ≤ C * ‖t‖ := by
    have b (u : ℂ) : ‖(L ∘ g) u‖ ≤ 1 :=
      (L.le_of_opNorm_le (nd.1 L hL) _).trans (by simpa using bd u)
    simpa only [q,map_smul,map_sub,Function.comp_apply] using slope_estimate pos (hol L hL) b ht nt
  have cauchy : Cauchy (map q (𝓝[≠] (0 : ℂ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    have a : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), C * ‖t‖ < ε / 2 :=
      ((continuous_const.mul continuous_norm).continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos hε : C * ‖(0 : ℂ)‖ < ε / 2))).filter_mono
          nhdsWithin_le_nhds
    let s := {t : ℂ | C * ‖t‖ < ε / 2 ∧ t ∈ ball 0 R ∧ t ≠ 0}
    have hs : s ∈ 𝓝[≠] (0 : ℂ) :=
      a.and (Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ pos)) self_mem_nhdsWithin)
    refine ⟨q '' s, image_mem_map hs,?_⟩
    rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (nd.2 _ (C * ‖t‖ + C * ‖u‖) (by unfold C; positivity) ?_)
      (by linarith [ht.1,hu.1])
    intro L hL
    rw [map_sub,← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans
      (add_le_add (close t ht.2.1 ht.2.2 L hL) (close u hu.2.1 hu.2.2 L hL))
  obtain ⟨d,hd⟩ := cauchy_map_iff_exists_tendsto.mp cauchy
  have h : HasDerivAt g d 0 := hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa only [zero_add] using hd)
  exact h.differentiableAt

/-- Only scalar values on affine complex lines are tested. -/
def Tests (D : Set (F →L[ℂ] ℂ)) (f : E → F) (U : Set E) : Prop :=
  ∀ (y v : E) (t : ℂ), y + t • v ∈ U →
    ∀ L ∈ D, DifferentiableAt ℂ (fun z : ℂ => L (f (y + z • v))) t

private theorem line_hol [CompleteSpace F] {D : Set (F →L[ℂ] ℂ)} (nd : Norming D)
    {f : E → F} (bd : ∀ u, ‖f u‖ ≤ 1) {U : Set E} (op : IsOpen U) (h : Tests D f U)
    (x v : E) (t : ℂ) (ht : x + t • v ∈ U) :
    DifferentiableAt ℂ (fun z : ℂ => f (x + z • v)) t := by
  let g (s : ℂ) := f (x + (s + t) • v)
  have ct : Continuous (fun s : ℂ => x + (s + t) • v) := by fun_prop
  obtain ⟨R,hr,inc⟩ := Metric.mem_nhds_iff.mp
    (ct.continuousAt.preimage_mem_nhds (op.mem_nhds (x := x + (0 + t) • v) (by simpa using ht)))
  have hol : DifferentiableAt ℂ g 0 := by
    apply strong_disk nd hr _ (fun _ => bd _)
    intro L hL a ha
    exact ((h x v (a+t) (inc ha) L hL).comp (f := fun z : ℂ => z+t) a
      ((differentiableAt_id (𝕜 := ℂ)).add_const t)).differentiableWithinAt
  have he : DifferentiableAt ℂ g (t - t) := by rwa [sub_self]
  simpa only [Function.comp_def,g,sub_add_cancel] using
    he.comp (f := fun z : ℂ => z-t) t ((differentiableAt_id (𝕜 := ℂ)).sub_const t)

private theorem mixed {C : ℂ → ℂ → F} {R : ℝ} (pos : 0 < R)
    (H : ∀ s ∈ ball 0 R, DifferentiableOn ℂ (C s) (ball 0 R))
    (G : ∀ t ∈ ball 0 R, DifferentiableOn ℂ (fun s => C s t) (ball 0 R))
    (bd : ∀ s t, ‖C s t‖ ≤ 1) {t : ℂ} (ht : t ∈ ball 0 R) :
    ‖C t t - C t 0 - (C 0 t - C 0 0)‖ ≤
      (2 / R * ‖t‖ + 2 / R * ‖t‖) / R * ‖t‖ := by
  have z : (0 : ℂ) ∈ ball 0 R := mem_ball_self pos
  have b (s : ℂ) (hs : s ∈ ball 0 R) : ‖C s t - C s 0‖ ≤ 2 / R * ‖t‖ := by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (H _ hs) (estimate (bd s)) ht
    rwa [dist_zero_right, dist_eq_norm] at h
  have m : MapsTo (fun s => C s t - C s 0) (ball 0 R)
      (closedBall (C 0 t - C 0 0) (2 / R * ‖t‖ + 2 / R * ‖t‖)) := by
    intro s hs
    rw [mem_closedBall,dist_eq_norm]
    exact norm_sub_le_of_le (b s hs) (b _ z)
  have q := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((G _ ht).sub (G _ z)) m ht
  rwa [dist_zero_right,dist_eq_norm] at q

variable [CompleteSpace F] {D : Set (F →L[ℂ] ℂ)} {f : E → F} {U : Set E} {x : E}

private theorem derivative_add (nd : Norming D) (bd : ∀ u, ‖f u‖ ≤ 1) (op : IsOpen U)
    (h : Tests D f U) (hx : x ∈ U) (u v : E) :
    deriv (fun s : ℂ => f (x + s • (u + v))) 0 =
      deriv (fun s : ℂ => f (x + s • u)) 0 + deriv (fun s : ℂ => f (x + s • v)) 0 := by
  let C (s t : ℂ) := f (x + s • u + t • v)
  have ct : Continuous (fun p : ℂ × ℂ => x + p.1 • u + p.2 • v) := by fun_prop
  obtain ⟨R,pos,i⟩ := Metric.mem_nhds_iff.mp
    ((ct.continuousAt (x := ((0:ℂ),(0:ℂ)))).preimage_mem_nhds
      (op.mem_nhds (x := x + (0 : ℂ) • u + (0 : ℂ) • v) (by simpa using hx)))
  have mem (s : ℂ) (hs : s ∈ ball 0 R) (t : ℂ) (ht : t ∈ ball 0 R) :
      x + s • u + t • v ∈ U := by
    exact i (show (s,t) ∈ ball ((0 : ℂ),(0 : ℂ)) R from
      mem_ball.mpr (max_lt (mem_ball.mp hs) (mem_ball.mp ht)))
  have H : ∀ s ∈ ball 0 R, DifferentiableOn ℂ (C s) (ball 0 R) :=
    fun s hs t ht => (line_hol nd bd op h _ _ _ (mem s hs t ht)).differentiableWithinAt
  have G : ∀ t ∈ ball 0 R, DifferentiableOn ℂ (fun s => C s t) (ball 0 R) := by
    intro t ht s hs
    have w : x + t • v + s • u ∈ U := by rw [add_right_comm]; exact mem s hs t ht
    simpa only [C,add_right_comm x (t • v)] using
      (line_hol nd bd op h _ _ _ w).differentiableWithinAt (s := ball 0 R)
  let q (v : E) (t : ℂ) := t⁻¹ • (f (x + t • v) - f x)
  have close : Tendsto (fun t : ℂ => q (u+v) t - (q u t + q v t)) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let g (t : ℂ) := (2 / R * ‖t‖ + 2 / R * ‖t‖) / R
    have cg : Continuous g := by unfold g; fun_prop
    have tg : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      rw [← show g 0 = 0 by simp [g]]
      exact cg.continuousAt.continuousWithinAt
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ tg
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) pos),
      self_mem_nhdsWithin] with t ht nt
    have ne : t ≠ 0 := nt
    have eq : q (u+v) t - (q u t + q v t) = t⁻¹ • (C t t - C t 0 - (C 0 t - C 0 0)) := by
      simp only [q,C,smul_add,zero_smul,add_zero,← add_assoc,smul_sub]
      abel
    rw [eq,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ne),mul_comm]
    exact mixed pos H G (fun _ _ => bd _) ht
  have td (w : E) : Tendsto (q w) (𝓝[≠] 0)
      (𝓝 (deriv (fun s : ℂ => f (x + s • w)) 0)) := by
    simpa only [zero_add,zero_smul,add_zero] using
      (hasDerivAt_iff_tendsto_slope_zero.mp
        (line_hol nd bd op h x w 0 (by simpa using hx)).hasDerivAt)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((td (u+v)).sub ((td u).add (td v))) close)

/-- A bounded function tested on complex lines by a norming collection of
scalar probes is Fréchet holomorphic. No dimension restriction on E. -/
theorem differentiableAt (nd : Norming D) (bd : ∀ u, ‖f u‖ ≤ 1) (op : IsOpen U)
    (h : Tests D f U) (hx : x ∈ U) : DifferentiableAt ℂ f x := by
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let g (v : E) (s : ℂ) := f (x + s • v)
  have hol (v : E) (nv : v ≠ 0) : DifferentiableOn ℂ (g v) (ball 0 (r / ‖v‖)) := by
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    apply line_hol nd bd op h
    apply inc
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (lt_div_iff₀ (norm_pos_iff.mpr nv)).mp (mem_ball_zero_iff.mp ht)
  let d : E →ₗ[ℂ] F := {
    toFun := fun v => deriv (g v) 0
    map_add' := fun u v => derivative_add nd bd op h hx u v
    map_smul' := by
      intro c v
      have hv : HasDerivAt (g v) (deriv (g v) 0) ((0 : ℂ) * c) := by
        rw [zero_mul]
        exact (line_hol nd bd op h x v 0 (by simpa using hx)).hasDerivAt
      have e : HasDerivAt (g (c • v)) (c • deriv (g v) 0) 0 := by
        simpa only [one_mul,Function.comp_def,g,mul_smul] using
          hv.scomp (h := fun t : ℂ => t * c) 0 ((hasDerivAt_id' (0:ℂ)).mul_const c)
      exact e.deriv }
  have b (v : E) : ‖d v‖ ≤ (2 / r) * ‖v‖ := by
    by_cases nv : v = 0
    · simp [nv]
    have p : 0 < r / ‖v‖ := div_pos hr (norm_pos_iff.mpr nv)
    exact (Complex.norm_deriv_le_div_of_mapsTo_ball (hol v nv)
      (estimate (fun _ => bd _)) p).trans_eq (by field_simp)
  let A := d.mkContinuous (2 / r) b
  suffices HasFDerivAt f A x from this.differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have small : ∀ᶠ v : E in 𝓝 0, 4 / r ^ 2 * ‖v‖ < ε :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε : 4 / r ^ 2 * ‖(0 : E)‖ < ε))
  filter_upwards [ball_mem_nhds (0:E) hr,small] with v hv sm
  by_cases nv : v = 0
  · simp [nv]
  have p := norm_pos_iff.mpr nv
  have h1 : (1:ℂ) ∈ ball 0 (r / ‖v‖) := by
    rw [mem_ball_zero_iff,norm_one,lt_div_iff₀ p,one_mul]
    exact mem_ball_zero_iff.mp hv
  have q := slope_estimate (div_pos hr p) (hol v nv) (fun _ => bd _) h1 one_ne_zero
  rw [dist_eq_norm,inv_one,one_smul,norm_one,mul_one] at q
  have q' : ‖f (x + v) - f x - A v‖ ≤
      (2 / (r / ‖v‖) + 2 / (r / ‖v‖)) / (r / ‖v‖) := by
    change ‖f (x + v) - f x - deriv (g v) 0‖ ≤ _
    simpa only [g,one_smul,zero_smul,add_zero] using q
  exact q'.trans (le_trans (b := 4 / r ^ 2 * ‖v‖ * ‖v‖)
    (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_right sm.le p.le))

end Surface.WeakDisks
end
