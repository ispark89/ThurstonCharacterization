/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.TransverseDevelopment
public import Mathlib.MeasureTheory.Covering.Vitali

@[expose] public section
/-! # Exhaustion of a real transverse interval by bands

Once regular crossing bands of arbitrarily small widths exist at almost
every point, the Vitali covering theorem produces finite disjoint bands
whose summed widths approach the full circumference. This separates the
measure-theoretic step from the geometric almost-everywhere crossing step.
-/
open Set MeasureTheory Filter Topology Metric Complex Surface Surface.FiniteType
open scoped BigOperators ENNReal NNReal Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat

/-- If allowed centered intervals are arbitrarily small at each point of
a conull subset, finite pairwise disjoint allowed intervals exhaust the
length of the interval. The witness is genuinely constructed via Vitali. -/
theorem finite_disjoint_width_exhaustion {c : ℝ} (hc : 0 < c)
    (G : Set ℝ) (full : volume (Ioo 0 c \ G) = 0)
    (allowed : ℝ → ℝ → Prop)
    (fine : ∀ x ∈ G ∩ Ioo 0 c, ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧
      closedBall x r ⊆ Ioo 0 c ∧ allowed x r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset (ℝ × ℝ)),
      (∀ p ∈ s, 0 < p.2 ∧ closedBall p.1 p.2 ⊆ Ioo 0 c ∧ allowed p.1 p.2) ∧
      (↑s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => closedBall p.1 p.2) ∧
      c - ε < ∑ p ∈ s, 2*p.2 ∧ (∑ p ∈ s, 2*p.2) ≤ c := by
  classical
  let t : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ closedBall p.1 p.2 ⊆ Ioo 0 c ∧ allowed p.1 p.2}
  let B : ℝ × ℝ → Set ℝ := fun p => closedBall p.1 p.2
  obtain ⟨u,ut,uc,ud,uf⟩ := Vitali.exists_disjoint_covering_ae
    (volume : Measure ℝ) (G ∩ Ioo 0 c) t (fun _ => (3:ℝ≥0)) Prod.snd Prod.fst B
    (fun p _ => Subset.rfl)
    (by
      intro p hp
      change volume (closedBall p.1 (3*p.2)) ≤ (3:ℝ≥0∞)*volume (closedBall p.1 p.2)
      rw [Real.volume_closedBall,Real.volume_closedBall]
      have h : 0 ≤ (2*p.2 : ℝ) := by
        have pp : 0 < p.2 := hp.1
        positivity
      have e : ENNReal.ofReal (2 * (3 * p.2)) = ENNReal.ofReal (3:ℝ) * ENNReal.ofReal (2*p.2) := by
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ))]
        congr 1
        ring
      rw [e]
      norm_num)
    (by intro p hp; exact ⟨p.1,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hp.1)⟩)
    (fun _ _ => isClosed_closedBall)
    (by
      intro x hx e he
      obtain ⟨r,hr,hre,sub,al⟩ := fine x hx e he
      exact ⟨(x,r),⟨hr,sub,al⟩,hre,rfl⟩)
  let U := ⋃ p ∈ u, B p
  have sub : U ⊆ Ioo 0 c := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    obtain ⟨pu,px⟩ := mem_iUnion.mp hp
    exact (ut pu).2.1 px
  have null : volume (Ioo 0 c \ U) = 0 := by
    have inc : Ioo 0 c \ U ⊆ (Ioo 0 c \ G) ∪ ((G ∩ Ioo 0 c) \ U) := by
      intro x hx
      by_cases hg : x ∈ G
      · exact Or.inr ⟨⟨hg,hx.1⟩,hx.2⟩
      · exact Or.inl ⟨hx.1,hg⟩
    exact measure_mono_null inc (measure_union_null full uf)
  have whole : volume U = ENNReal.ofReal c := by
    have h := measure_sdiff_null (s := Ioo 0 c) null
    have eq : Ioo 0 c \ (Ioo 0 c \ U) = U := by
      ext x
      constructor
      · intro hx
        by_contra hu
        exact hx.2 ⟨hx.1,hu⟩
      · intro hx
        exact ⟨sub hx,fun he => he.2 hx⟩
    rw [eq,Real.volume_Ioo,sub_zero] at h
    exact h
  have hsum : (∑' p : u, volume (B p)) = ENNReal.ofReal c := by
    let : Countable u := uc.to_subtype
    rw [← measure_biUnion uc ud (fun _ _ => isClosed_closedBall.measurableSet)]
    exact whole
  rw [tsum_eq_iSup_sum] at hsum
  by_cases hce : c - ε < 0
  · exact ⟨∅,by simp,by simp,by simpa using hce,by simp [hc.le]⟩
  have thresh : ENNReal.ofReal (c-ε) < ENNReal.ofReal c :=
    (ENNReal.ofReal_lt_ofReal_iff hc).mpr (by linarith)
  rw [← hsum] at thresh
  obtain ⟨F,hF⟩ := lt_iSup_iff.mp thresh
  let s : Finset (ℝ × ℝ) := F.map ⟨Subtype.val,Subtype.val_injective⟩
  have su : ∀ p ∈ s, p ∈ u := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  have sd : (↑s : Set (ℝ × ℝ)).PairwiseDisjoint B := fun p hp q hq ne =>
    ud (su p hp) (su q hq) ne
  have nn : ∀ p ∈ s, 0 ≤ 2*p.2 := fun p hp => mul_nonneg (by norm_num) (ut (su p hp)).1.le
  have es : (∑ p ∈ F, volume (B p)) = ENNReal.ofReal (∑ p ∈ s, 2*p.2) := by
    rw [ENNReal.ofReal_sum_of_nonneg nn]
    simp [s,Finset.sum_map,B,Real.volume_closedBall]
  have up : (∑ p ∈ F, volume (B p)) ≤ ENNReal.ofReal c := by
    rw [← hsum]
    exact le_iSup (fun F : Finset u => ∑ p ∈ F, volume (B p)) F
  rw [es] at hF up
  refine ⟨s,fun p hp => ut (su p hp),sd,?_,?_⟩
  · exact lt_of_not_ge fun h => (not_lt_of_ge (ENNReal.ofReal_le_ofReal h)) hF
  · exact (ENNReal.ofReal_le_ofReal_iff hc.le).mp up

/-- The width sums of a sequence of finite allowed families converge
to the circumference, rather than merely forming a dense supremum. -/
theorem disjoint_widths_tendsto {c : ℝ} (hc : 0 < c)
    (G : Set ℝ) (full : volume (Ioo 0 c \ G) = 0)
    (allowed : ℝ → ℝ → Prop)
    (fine : ∀ x ∈ G ∩ Ioo 0 c, ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧
      closedBall x r ⊆ Ioo 0 c ∧ allowed x r) :
    ∃ s : ℕ → Finset (ℝ × ℝ),
      (∀ n p, p ∈ s n → 0 < p.2 ∧ closedBall p.1 p.2 ⊆ Ioo 0 c ∧ allowed p.1 p.2) ∧
      (∀ n, (↑(s n) : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => closedBall p.1 p.2)) ∧
      Tendsto (fun n => ∑ p ∈ s n, 2*p.2) atTop (𝓝 c) := by
  classical
  have ex (n : ℕ) := finite_disjoint_width_exhaustion hc G full allowed fine
    (1 / ((n:ℝ)+1)) (by positivity)
  choose s hs hd hl hu using ex
  refine ⟨s,hs,hd,?_⟩
  have lower : Tendsto (fun n : ℕ => c - 1 / ((n:ℝ)+1)) atTop (𝓝 c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    (fun n => (hl n).le) hu

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}

/-- If compact injective vertical segments in the maximal development
exist for almost every core point, these segments furnish embedded bands
whose disjoint base intervals exhaust the core circumference.
The injectivity across *different* bands and their crossings with a
second curve require separate global geometric arguments. -/
theorem transverse_band_widths_tendsto (q : QuadraticDifferential P) (A : Cylinder P)
    (G : Set ℝ) (full : volume (Ioo 0 A.c \ G) = 0)
    (a b : ℝ → ℝ)
    (regular : ∀ x ∈ G ∩ Ioo 0 A.c,
      a x ≤ b x ∧
      (fun s : ℝ => (x : ℂ) + (s : ℂ)*I) '' Icc (a x) (b x) ⊆ transverseDomain q A ∧
      InjOn (transverseDevelopment q A)
        ((fun s : ℝ => (x : ℂ) + (s : ℂ)*I) '' Icc (a x) (b x))) :
    ∃ s : ℕ → Finset (ℝ × ℝ),
      (∀ n p, p ∈ s n → 0 < p.2 ∧ closedBall p.1 p.2 ⊆ Ioo 0 A.c ∧
        let B := transverseRect (p.1-p.2) (p.1+p.2) (a p.1-p.2) (b p.1+p.2)
        B ⊆ transverseDomain q A ∧ InjOn (transverseDevelopment q A) B ∧
          NaturalDevelopment q B (transverseDevelopment q A)) ∧
      (∀ n, (↑(s n) : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => closedBall p.1 p.2)) ∧
      Tendsto (fun n => ∑ p ∈ s n, 2*p.2) atTop (𝓝 A.c) := by
  let allowed (x r : ℝ) :=
    let B := transverseRect (x-r) (x+r) (a x-r) (b x+r)
    B ⊆ transverseDomain q A ∧ InjOn (transverseDevelopment q A) B ∧
      NaturalDevelopment q B (transverseDevelopment q A)
  apply disjoint_widths_tendsto A.cpos G full allowed
  intro x hx ε hε
  obtain ⟨ab,seg,inj⟩ := regular x hx
  obtain ⟨δ,hδ,sub,ii,nd⟩ := transverse_band_of_segment q A ab seg inj
  let r := min δ (min ε (min (x/2) ((A.c-x)/2)))
  have rp : 0 < r := lt_min hδ (lt_min hε (lt_min (by linarith [hx.2.1]) (by linarith [hx.2.2])))
  have rd : r ≤ δ := min_le_left _ _
  have re : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have rx : r ≤ x/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rc : r ≤ (A.c-x)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,rp,re,?_,?_⟩
  · intro y hy
    have d : |y-x| ≤ r := by simpa [Real.dist_eq] using hy
    have dd := abs_le.mp d
    exact ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
  · have inc : transverseRect (x-r) (x+r) (a x-r) (b x+r) ⊆
        transverseRect (x-δ) (x+δ) (a x-δ) (b x+δ) := by
      rintro z ⟨h1,h2,h3,h4⟩
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    exact ⟨inc.trans sub,ii.mono inc,
      ⟨nd.hol.mono inc,fun z hz => nd.avoids z (inc hz),fun z hz => nd.unit z (inc hz)⟩⟩

end RiemannSurface.Flat
