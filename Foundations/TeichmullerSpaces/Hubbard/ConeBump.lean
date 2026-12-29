/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatModel

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X}
  {p : X}

def coneRadius (B : ConeCoordinate q p) (x : X) := Real.sqrt ‖B.squaredCoord x‖

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem coneRadius_cont (B : ConeCoordinate q p) :
    ContinuousOn (coneRadius B) B.surfaceDomain :=
  B.squaredCoord_continuousOn.norm.sqrt

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem coneRadius_zero (B : ConeCoordinate q p) : coneRadius B p = 0 := by
  simp [coneRadius,B.squaredCoord_zero]

omit [T2Space X] in
theorem radius_germ (B : ConeCoordinate q p) (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {z : ℂ} (hz : z ∈ D) (src : f z ∈ B.surfaceDomain) (ne : f z ≠ p) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝 z, coneRadius B (f w) = ‖w-c‖ := by
  have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds hz)
  obtain ⟨c,hc⟩ := ConeFan.germ_square (h := B.squaredCoord ∘ f)
    (B.squaredCoord_ne_zero src ne) (by
      filter_upwards [op.mem_nhds hz,ct (B.surfaceDomain_open.mem_nhds src)] with w hw hs
      exact ⟨B.squaredCoord_analyticAt op nf hw hs,B.squaredCoord_deriv_sq op nf hw hs⟩)
  refine ⟨c,?_⟩
  filter_upwards [hc] with w e
  change B.squaredCoord (f w) = (w-c)^2 at e
  rw [coneRadius,e,norm_pow,Real.sqrt_sq (norm_nonneg _)]

theorem stretch_lower (pos : 0 < K) (w : ℂ) :
    ‖w‖ ≤ ‖stretch 1 (1/K) w‖ * (‖stretch 1 K‖ + 1) := by
  have e : stretch 1 K (stretch 1 (1/K) w) = w := (stretchHomeo pos).symm_apply_apply w
  have h := (stretch 1 K).le_opNorm (stretch 1 (1/K) w)
  rw [e] at h
  linarith [norm_nonneg (stretch 1 (1/K) w)]

private def cap (b x : ℝ) := min b (max 0 (2*b - x))

private theorem cap_lip (b x y : ℝ) : dist (cap b x) (cap b y) ≤ |x-y| := by
  unfold cap
  rw [Real.dist_eq,abs_le]
  have h := le_abs_self (x-y)
  have h' := neg_le_abs (x-y)
  constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem flat_bump {U T : Set X} {F : X → ℝ} (uo : IsOpen U) (cl : IsClosed T)
    (tu : T ⊆ U) (zero : ∀ x ∈ U, x ∉ T → F x = 0)
    (ct : ContinuousOn F U) (rng : ∀ x ∈ U, F x ∈ Icc 0 1)
    (lip : ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
      ∀ z ∈ D, f z ∈ U → ∀ᶠ w in 𝓝 z, dist (F (f z)) (F (f w)) ≤ ‖stretch 1 (1/K) (w-z)‖) :
    ∃ φ : FlatTest q K, EqOn φ.val F U ∧ ∀ x ∉ T, φ.val x = 0 := by
  classical
  let ψ := fun x => if x ∈ U then F x else 0
  have eq : EqOn ψ F U := fun _ h => ite_eq_left h
  have ne (x : X) (h : x ∉ T) : ψ x = 0 := by
    by_cases m : x ∈ U
    · exact (eq m).trans (zero x m h)
    exact ite_eq_right m
  have ψct : Continuous ψ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases m : x ∈ U
    · apply (ct.continuousAt (uo.mem_nhds m)).congr
      filter_upwards [uo.mem_nhds m] with y hy
      exact (eq hy).symm
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [cl.isOpen_compl.mem_nhds (show x ∈ Tᶜ from fun h => m (tu h))] with y hy
    exact (ne _ hy).symm
  refine ⟨⟨ψ,ψct,?_,?_⟩,eq,ne⟩
  · intro x
    unfold ψ
    split
    · exact rng _ (by assumption)
    exact ⟨le_rfl,zero_le_one⟩
  intro E g oe ng z hz
  have cg := ng.hol.continuousOn.continuousAt (oe.mem_nhds hz)
  by_cases m : g z ∈ U
  · filter_upwards [cg (uo.mem_nhds m),lip oe ng z hz m] with w hw h
    rw [eq m,eq hw]; exact h
  have notin : g z ∈ Tᶜ := fun h => m (tu h)
  filter_upwards [cg (cl.isOpen_compl.mem_nhds notin)] with w hw
  simp [ne _ notin,ne _ hw]

/-- Flatten the cone profile near the center and the outer edge. -/
theorem cone_bump (B : ConeCoordinate q p) (pos : 0 < K) {N : Set X}
    (no : IsOpen N) (pn : p ∈ N) :
    ∃ φ : FlatTest q K, 0 < φ.val p ∧ ∀ y ∉ N, φ.val y = 0 := by
  obtain ⟨U,L,uo,pu,lc,ul,src,out,r,rp,away⟩ := B.compact_neighborhood no pn
  let a := ‖stretch 1 K‖ + 1
  have al : 1 ≤ a := by unfold a; linarith [norm_nonneg (stretch 1 K)]
  have ap : 0 < a := zero_lt_one.trans_le al
  let b := min 1 (Real.sqrt r / 3)
  have bp : 0 < b := lt_min zero_lt_one (by positivity)
  let ρ := coneRadius B
  let F := fun x => cap b (ρ x) / a
  have ct : ContinuousOn ρ L := (coneRadius_cont B).mono src
  let T := L ∩ ρ ⁻¹' Iic (2*b)
  have cl : IsClosed T := ct.preimage_isClosed_of_isClosed lc.isClosed isClosed_Iic
  have tu : T ⊆ U := by
    rintro x ⟨xl,xs⟩
    by_contra h
    have lt : 2*b < Real.sqrt r := by
      unfold b
      linarith [min_le_right (1:ℝ) (Real.sqrt r/3),Real.sqrt_pos.mpr rp]
    exact lt.not_ge ((Real.sqrt_le_sqrt (away x ⟨xl,h⟩)).trans xs)
  have zero (x : X) (xu : x ∈ U) (h : x ∉ T) : F x = 0 := by
    have high : 2*b < ρ x := lt_of_not_ge (fun m => h ⟨ul xu,m⟩)
    simp [F,cap,max_eq_left (sub_nonpos.mpr high.le),min_eq_right bp.le]
  have cf : ContinuousOn F U := by
    have cr := ct.mono ul
    unfold F cap
    fun_prop
  have rng (x : X) (_ : x ∈ U) : F x ∈ Icc 0 1 :=
    ⟨div_nonneg (le_min bp.le (le_max_left _ _)) ap.le,
      (div_le_one ap).mpr ((min_le_left _ _).trans ((min_le_left _ _).trans al))⟩
  obtain ⟨φ,eq,ne⟩ := flat_bump (q := q) (K := K) uo cl tu zero cf rng (by
    intro E g oe ng z hz m
    have cg := ng.hol.continuousOn.continuousAt (oe.mem_nhds hz)
    by_cases center : g z = p
    · have cr := ct.continuousAt (mem_of_superset (uo.mem_nhds m) ul)
      have below : ρ (g z) < b := by rw [center]; exact (coneRadius_zero B).trans_lt bp
      filter_upwards [cg (cr (gt_mem_nhds below))] with w hi
      have big : b ≤ 2*b-ρ (g w) := by change ρ (g w) < b at hi; linarith
      have big' : b ≤ 2*b-ρ (g z) := by linarith
      simp [F,cap,min_eq_left (big.trans (le_max_right _ _)),min_eq_left (big'.trans (le_max_right _ _))]
    obtain ⟨c,hc⟩ := radius_germ B oe ng hz (src (ul m)) center
    filter_upwards [hc] with w e
    simp only [F,ρ,e,hc.self_of_nhds]
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have l := cap_lip b ‖z-c‖ ‖w-c‖
    rw [Real.dist_eq] at l
    exact l.trans ((abs_norm_sub_norm_le _ _).trans (by
      rw [sub_sub_sub_cancel_right,norm_sub_rev]
      exact stretch_lower pos _)))
  refine ⟨φ,?_,fun y hy => ne y (fun h => hy (out h.1))⟩
  rw [eq pu]
  have big : b ≤ 2*b-ρ p := by unfold ρ; rw [coneRadius_zero]; linarith
  simpa [F,cap,min_eq_left (big.trans (le_max_right _ _))] using div_pos bp ap
end Teichmuller.Hubbard
