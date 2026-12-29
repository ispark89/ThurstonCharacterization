/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ShorteningData
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section
open Set Filter Topology Metric
noncomputable section
namespace Teichmuller.Hubbard

/-- The midpoint inequality is only required on individual neighborhoods. -/
structure LocalMid {Y : Type} [TopologicalSpace Y] (d : Y → Y → ℝ) (m : Y → Y → Y)
    (U : Set Y) : Prop where
  nonneg : ∀ a ∈ U, ∀ b ∈ U, 0 ≤ d a b
  refl : ∀ a ∈ U, d a a = 0
  symm : ∀ a ∈ U, ∀ b ∈ U, d a b = d b a
  pos : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → 0 < d a b
  ct : ContinuousOn (Function.uncurry d) (U ×ˢ U)
  ct_mid : ∀ a ∈ U, ContinuousAt (Function.uncurry m) (a,a)
  triangle : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, d a c ≤ d a b + d b c
  same : ∀ a ∈ U, m a a = a
  avg : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ e ∈ U, d (m a b) (m c e) ≤ (d a c + d b e)/2

theorem LocalMid.mono {Y : Type} [TopologicalSpace Y] {d : Y → Y → ℝ} {m : Y → Y → Y}
    {U V : Set Y} (h : LocalMid d m U) (s : V ⊆ U) : LocalMid d m V where
  nonneg _ a _ b := h.nonneg _ (s a) _ (s b)
  refl _ a := h.refl _ (s a)
  symm _ a _ b := h.symm _ (s a) _ (s b)
  pos _ a _ b := h.pos _ (s a) _ (s b)
  ct := h.ct.mono (prod_mono s s)
  ct_mid _ a := h.ct_mid _ (s a)
  triangle _ a _ b _ c := h.triangle _ (s a) _ (s b) _ (s c)
  same _ a := h.same _ (s a)
  avg _ a _ b _ c _ e := h.avg _ (s a) _ (s b) _ (s c) _ (s e)

section
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] {d : Y → Y → ℝ} {m : Y → Y → Y}

private theorem uniform_mid_size {P : Set Y → Prop}
    (loc : ∀ x, ∃ U ∈ 𝓝 x, P U) (mono : ∀ U V, P U → V ⊆ U → P V) :
    ∃ r > 0, ∀ x : Y, P (ball x r) := by
  choose U nh h using loc
  have cov : univ ⊆ ⋃ x, interior (U x) := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (nh x)⟩
  obtain ⟨r,rp,sub⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun _ => isOpen_interior) cov
  refine ⟨r,rp,?_⟩
  intro x
  obtain ⟨y,s⟩ := sub x (mem_univ _)
  exact mono _ _ (h y) (s.trans interior_subset)

private theorem uniform_mid_control {r : ℝ} (rp : 0 < r)
    (ct : ∀ a : Y, ContinuousAt (Function.uncurry m) (a,a)) :
    ∃ δ > 0, ∀ x : Y, ∀ a ∈ ball x δ, ∀ b ∈ ball x δ, ∀ c ∈ ball x δ,
      ∀ e ∈ ball x δ, dist (m a b) (m c e) < r := by
  let P := fun U : Set Y => ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ e ∈ U, dist (m a b) (m c e) < r
  apply uniform_mid_size (P := P) _ (fun _ _ h s a ha b hb c hc e he =>
    h a (s ha) b (s hb) c (s hc) e (s he))
  intro x
  obtain ⟨δ,dp,h⟩ := Metric.continuousAt_iff.mp (ct x) _ (half_pos rp)
  refine ⟨ball x δ,ball_mem_nhds _ dp,?_⟩
  intro a ha b hb c hc e he
  have l : dist (m a b) (m x x) < r/2 := h (x := (a,b)) (by rw [Prod.dist_eq]; exact max_lt ha hb)
  have t : dist (m c e) (m x x) < r/2 := h (x := (c,e)) (by rw [Prod.dist_eq]; exact max_lt hc he)
  linarith [dist_triangle_right (m a b) (m c e) (m x x)]

private theorem annulus_bound {r δ : ℝ} (rp : 0 < r)
    (localM : ∀ x : Y, LocalMid d m (ball x r)) (dp : 0 < δ) :
    ∃ t > 0, ∀ a b, δ ≤ dist a b → dist a b ≤ r/2 → t ≤ d a b := by
  let A : Set (Y × Y) := {p | dist p.1 p.2 ∈ Icc δ (r/2)}
  have kc : IsCompact A := (isClosed_Icc.preimage continuous_dist).isCompact
  have ct : ContinuousOn (Function.uncurry d) A := by
    rintro ⟨a,b⟩ ⟨_,h⟩
    apply ContinuousAt.continuousWithinAt
    exact (localM a).ct.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self rp,by rw [mem_ball,dist_comm]; exact h.trans_lt (half_lt_self rp)⟩)
  rcases A.eq_empty_or_nonempty with eq|ne
  · exact ⟨1,one_pos,fun a b l h => ((show (a,b) ∉ A by simp [eq]) ⟨l,h⟩).elim⟩
  obtain ⟨⟨a,b⟩,⟨l,h⟩,low⟩ := kc.exists_isMinOn ne ct
  refine ⟨d a b,(localM a).pos _ (mem_ball_self rp) b ?_ ?_,fun x y u v => low (a := (x,y)) ⟨u,v⟩⟩
  · rw [mem_ball,dist_comm]; exact h.trans_lt (half_lt_self rp)
  exact dist_pos.mp (dp.trans_le l)
end

/-- Preserve the local operations near the diagonal. Reset only the
distances of far pairs, where the local axioms give no information. -/
theorem global_mid {Y : Type} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [CompactSpace Y] {d : Y → Y → ℝ} {m : Y → Y → Y}
    (loc : ∀ x, ∃ U ∈ 𝓝 x, LocalMid d m U) :
    ∃ B : ShorteningData Y, B.mid = m ∧ ∀ x, ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V, B.d a b = d a b := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨r,rp,h⟩ := uniform_mid_size loc (fun _ _ H s => H.mono s)
  obtain ⟨t,tp,ctrl⟩ := uniform_mid_control (half_pos rp)
    (fun x => (h x).ct_mid x (mem_ball_self rp))
  let δ := min (r/4) t
  have dp : 0 < δ := lt_min (by positivity) tp
  have dr : δ ≤ r/4 := min_le_left _ _
  have dt : δ ≤ t := min_le_right _ _
  obtain ⟨u,up,ann⟩ := annulus_bound rp h dp
  let ρ := min 1 u / 8
  have p : 0 < ρ := div_pos (lt_min one_pos up) (by norm_num)
  have l : 4*ρ < 1 := by unfold ρ; linarith [min_le_left 1 u]
  have k : 4*ρ < u := by unfold ρ; linarith [min_le_right 1 u]
  let D := fun a b : Y => if dist a b ≤ r/2 then d a b else 1
  have eq (a b : Y) (e : dist a b ≤ r/2) : D a b = d a b := ite_eq_left e
  have near (a b : Y) (e : D a b ≤ 4*ρ) : dist a b < δ := by
    by_cases cut : dist a b ≤ r/2
    · rw [eq _ _ cut] at e
      exact lt_of_not_ge (fun f => k.not_ge ((ann _ _ f cut).trans e))
    rw [show D a b = 1 from ite_eq_right cut] at e
    exact (l.not_ge e).elim
  have same (a b : Y) (e : D a b ≤ 4*ρ) : D a b = d a b :=
    eq _ _ (by linarith [near a b e])
  have inside (a b : Y) (e : D a b ≤ 4*ρ) : a ∈ ball b r :=
    (mem_ball.mpr (by linarith [near a b e]))
  have close (a b : Y) (e : D a b ≤ 4*ρ) : b ∈ ball a t := by
    rw [mem_ball,dist_comm]; exact (near _ _ e).trans_le dt
  have nn (a b : Y) : 0 ≤ D a b := by
    unfold D
    split
    · rename_i e
      exact (h b).nonneg _ (mem_ball.mpr (e.trans_lt (half_lt_self rp))) _ (mem_ball_self rp)
    exact zero_le_one
  have sy (a b : Y) : D a b = D b a := by
    unfold D
    rw [dist_comm b]
    split
    · rename_i e
      exact (h b).symm _ (mem_ball.mpr (e.trans_lt (half_lt_self rp))) _ (mem_ball_self rp)
    rfl
  have triangle (a b c : Y) (ab : D a b ≤ 4*ρ) (bc : D b c ≤ 4*ρ) :
      D a c ≤ D a b + D b c := by
    rw [same _ _ ab,same _ _ bc,eq a c (by linarith [near a b ab,near b c bc,dist_triangle a b c])]
    exact (h b).triangle _ (inside _ _ ab) _ (mem_ball_self rp) _
      (inside c b (by rwa [sy c b]))
  have avg (a b c e : Y) (ab : D a b ≤ 4*ρ) (ac : D a c ≤ 4*ρ) (ae : D a e ≤ 4*ρ)
      (_ : D b c ≤ 4*ρ) (be : D b e ≤ 4*ρ) (_ : D c e ≤ 4*ρ) :
      D (m a b) (m c e) ≤ (D a c + D b e)/2 := by
    have short := ctrl a a (mem_ball_self tp) _ (close a b ab) _ (close a c ac) _ (close a e ae)
    rw [eq _ _ short.le,same _ _ ac,same _ _ be]
    exact (h a).avg _ (mem_ball_self rp) _ (inside b a (by rwa [sy b a]))
      _ (inside c a (by rwa [sy c a])) _ (inside e a (by rwa [sy e a]))
  have refl (a : Y) : D a a = 0 := by
    rw [eq _ _ (by rw [dist_self]; positivity)]; exact (h a).refl _ (mem_ball_self rp)
  refine ⟨⟨D,m,ρ,p,nn,refl,sy,triangle,avg,fun a => (h a).same a (mem_ball_self rp)⟩,rfl,?_⟩
  intro x
  refine ⟨ball x δ,ball_mem_nhds _ dp,?_⟩
  intro a ha b hb
  apply eq
  rw [mem_ball] at ha hb
  linarith [dist_triangle_right a b x]

end Teichmuller.Hubbard
