/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatDistance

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

omit [IsManifold 𝓘(ℂ) ω X] in
/-- A continuous local metric dominated by the flat chord in every regular
parameter is, after shrinking the patch, dominated by the global dual metric.
The comparison neighborhood may include the cone point itself. -/
theorem local_flat_le [CompactSpace X] {U : Set X} (op : IsOpen U) {d : X → X → ℝ}
    (ct : ContinuousOn (Function.uncurry d) (U ×ˢ U))
    (nonneg : ∀ a ∈ U, ∀ b ∈ U, 0 ≤ d a b)
    (refl : ∀ a ∈ U, d a a = 0)
    (symm : ∀ a ∈ U, ∀ b ∈ U, d a b = d b a)
    (pos : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → 0 < d a b)
    (tri : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, d a c ≤ d a b + d b c)
    (lip : ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
      ∀ z ∈ D, f z ∈ U → ∀ᶠ w in 𝓝 z, d (f z) (f w) ≤ ‖stretch 1 (1/K) (w-z)‖)
    {x : X} (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V, d a b ≤ flatDist q K a b := by
  have row (a : X) (ha : a ∈ U) : ContinuousOn (d a) U :=
    ct.comp (f := fun z => (a,z)) (by fun_prop) (fun _ hz => ⟨ha,hz⟩)
  obtain ⟨O,oo,xo,ou⟩ := normal_exists_closure_subset isClosed_singleton op (singleton_subset_iff.mpr hx)
  have ox : x ∈ O := xo (mem_singleton _)
  obtain ⟨T,xt,cl,subO⟩ := exists_mem_nhds_isClosed_subset (oo.mem_nhds ox)
  have sub : O ⊆ U := subset_closure.trans ou
  let A := closure O \ interior T
  have kc : IsCompact A := (isClosed_closure.sdiff isOpen_interior).isCompact
  have gap : ∃ r > 0, ∀ y ∈ A, r ≤ d x y := by
    by_cases h : A.Nonempty
    · obtain ⟨y,hy,min⟩ := kc.exists_isMinOn h ((row x hx).mono (sdiff_subset.trans ou))
      have ne : x ≠ y := by rintro rfl; exact hy.2 (mem_interior_iff_mem_nhds.mpr xt)
      exact ⟨d x y,pos x hx y (ou hy.1) ne,fun _ m => min m⟩
    exact ⟨1,one_pos,fun y m => (h ⟨y,m⟩).elim⟩
  obtain ⟨r,rp,away⟩ := gap
  let t := min 1 (r/2)
  have tp : 0 < t := lt_min one_pos (half_pos rp)
  have tl : t ≤ 1 := min_le_left _ _
  have tr : t ≤ r/2 := min_le_right _ _
  let V := O ∩ d x ⁻¹' Iio (t/2)
  have vm : V ∈ 𝓝 x := inter_mem (oo.mem_nhds ox) ((row x hx).continuousAt (op.mem_nhds hx)
    (gt_mem_nhds (by rw [refl _ hx]; exact half_pos tp)))
  refine ⟨V,vm,?_⟩
  intro a ha b hb
  have au := sub ha.1
  have bu := sub hb.1
  have da : d x a < t/2 := ha.2
  have db : d x b < t/2 := hb.2
  have near : d a b ≤ t := by linarith [tri a au x hx b bu,symm a au x hx]
  let F := fun y => max 0 (t - d a y)
  have zero (y : X) (yo : y ∈ O) (yn : y ∉ T) : F y = 0 := by
    have ym : y ∈ A := ⟨subset_closure yo,fun h => yn (interior_subset h)⟩
    exact max_eq_left (by linarith [away y ym,tri x hx a au y (sub yo)])
  have cf : ContinuousOn F O := by
    have dct := (row a au).mono sub
    unfold F; fun_prop
  have rng (y : X) (yo : y ∈ O) : F y ∈ Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ (nonneg a au y (sub yo))).trans tl)⟩
  have loc {D : Set ℂ} {f : ℂ → X} (od : IsOpen D) (nf : NaturalDevelopment q D f)
      (z : ℂ) (hz : z ∈ D) (zo : f z ∈ O) :
      ∀ᶠ w in 𝓝 z, dist (F (f z)) (F (f w)) ≤ ‖stretch 1 (1/K) (w-z)‖ := by
    have zu := sub zo
    filter_upwards [lip od nf z hz zu,
      nf.hol.continuousOn.continuousAt (od.mem_nhds hz) (op.mem_nhds zu)] with w h wu
    have fwd := tri a au (f z) zu (f w) wu
    have rev := tri a au (f w) wu (f z) zu
    rw [symm (f w) wu (f z) zu] at rev
    rw [Real.dist_eq,abs_le]
    constructor <;> simp only [F,max_def] <;> split_ifs <;> linarith
  obtain ⟨φ,eq,_⟩ := flat_bump oo cl subO zero cf rng loc
  have bound := test_le_flatDist φ a b
  rw [eq ha.1,eq hb.1,Real.dist_eq] at bound
  unfold F at bound
  rw [refl a au,sub_zero,max_eq_right tp.le,max_eq_right (sub_nonneg.mpr near),
    sub_sub_cancel,abs_of_nonneg (nonneg a au b bu)] at bound
  exact bound

end Teichmuller.Hubbard
