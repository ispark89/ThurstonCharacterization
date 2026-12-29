/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.JointMotion
public import Foundations.Quasiconformal.WeakDisks

@[expose] public section

/-! # Affine-line tests for maps to a thrice-punctured sphere

For all directions at once, Schwarz gives continuity of a line-holomorphic
map omitting three fixed values. An affine chart now reduces strong
holomorphy to bounded scalar line tests.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology Metric
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Surface.Motion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → Y} {x : E}

/-- Holomorphy tested only along affine complex lines. -/
def OnLines (f : E → Y) (U : Set E) : Prop :=
  ∀ (b v : E) (t : ℂ), b + t • v ∈ U →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => f (b + z • v)) t

/-- At the origin every direction has the same image. Joint continuity
for maps omitting three values therefore applies even though the unit
direction of a displacement has no continuous extension to zero. -/
theorem continuous_of_lines {P : Set Y} (fin : P.Finite) (hp : 3 ≤ P.ncard)
    (op : IsOpen U) (hx : x ∈ U) (line : OnLines f U) (omitP : ∀ z ∈ U, f z ∉ P) :
    ContinuousAt f x := by
  let dir (v : E) := (↑‖v‖ : ℂ)⁻¹ • v
  have dir_bd (v : E) : ‖dir v‖ ≤ 1 := by
    by_cases e : v = 0
    · simp [e,dir]
    simp only [dir,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr e),le_refl]
  let g (z : ℂ) (v : E) := f (x + z • dir v)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  have good : ∀ᶠ z : ℂ in 𝓝 0, ∀ v : E, x + z • dir v ∈ U := by
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    intro v
    apply sub
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (dir_bd v)).trans_lt (mem_ball_zero_iff.mp hz)
  have cg : ContinuousAt (fun p : ℂ × E => g p.1 p.2) (0,0) := by
    apply normal_continuous (f := g) fin hp
    · simp only [g,zero_smul,add_zero]
      exact continuousAt_const
    · exact good.mono fun z hz v => line x (dir v) z (hz v)
    · filter_upwards [continuous_fst.continuousAt.eventually good] with p h
      exact omitP _ (h _)
  let d (y : E) := ((↑‖y-x‖ : ℂ),y-x)
  have hd : ContinuousAt d x := by unfold d; fun_prop
  have de : d x = (0,0) := by simp [d]
  rw [← de] at cg
  apply (cg.comp hd).congr
  filter_upwards with y
  have he (v : E) : (↑‖v‖ : ℂ) • dir v = v := by
    by_cases e : v = 0
    · simp [e]
    exact smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr e) _
  simp [d,g,he]

private theorem scalar_of_lines {u : E → ℂ} (op : IsOpen U) (hx : x ∈ U)
    (cont : ContinuousAt u x)
    (lines : ∀ (b v : E) (t : ℂ), b + t • v ∈ U →
      DifferentiableAt ℂ (fun z : ℂ => u (b + z • v)) t) :
    DifferentiableAt ℂ u x := by
  classical
  obtain ⟨V,sub,hV,hxV⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (op.mem_nhds hx) (cont.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)))
  let g (y : E) := if y ∈ V then u y - u x else 0
  have bd (y : E) : ‖g y‖ ≤ 1 := by
    by_cases e : y ∈ V
    · unfold g; rw [ite_eq_left e,← dist_eq_norm]
      exact (mem_ball.mp (sub e).2).le
    · simp [g,e]
  let D : Set (ℂ →L[ℂ] ℂ) := {ContinuousLinearMap.id ℂ ℂ}
  have nd : WeakDisks.Norming D := by
    constructor
    · rintro _ (rfl : _ = _)
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun _ => by simp)
    · exact fun z c _ h => h _ rfl
  have h : WeakDisks.Tests D g V := by
    rintro b v t ht _ (rfl : _ = _)
    apply ((lines b v t (sub ht).1).sub_const (u x)).congr_of_eventuallyEq
    have ct : Continuous (fun z : ℂ => b + z • v) := by fun_prop
    filter_upwards [ct.continuousAt.eventually (hV.eventually_mem ht)] with z hz
    simp [g,hz]
  apply ((WeakDisks.differentiableAt nd bd hV h hxV).add_const (u x)).congr_of_eventuallyEq
  filter_upwards [hV.eventually_mem hxV] with y hy
  simp [g,hy]

/-- The omitted-values condition gives continuity, hence local boundedness
in an affine chart. Scalar line tests then imply Fréchet differentiability. -/
theorem holomorphic_of_lines {P : Set Y} (fin : P.Finite) (hp : 3 ≤ P.ncard)
    (inf : ∞ ∈ P) (op : IsOpen U) (hx : x ∈ U) (line : OnLines f U)
    (omitP : ∀ z ∈ U, f z ∉ P) : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f x := by
  have c := continuous_of_lines fin hp op hx line omitP
  have ne (z : E) (hz : z ∈ U) : f z ≠ ∞ := fun e => omitP z hz (e.symm ▸ inf)
  have co : ContinuousAt (fun y => south (f y)) x :=
    (south.continuousAt (show f x ∈ south.source by rw [south_source]; exact ne x hx)).comp c
  have d := scalar_of_lines op hx co fun b v t ht => dsouth (line b v t ht) (ne _ ht)
  apply (dcoe d).congr_of_eventuallyEq
  filter_upwards [op.eventually_mem hx] with y hy
  exact (coe_south (ne _ hy)).symm

end Surface.Motion
end
