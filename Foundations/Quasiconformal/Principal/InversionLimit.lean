/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.Inversion
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

abbrev asMap (g : ℂ ≃ₜ ℂ) : C(ℂ,ℂ) := ⟨g,g.continuous⟩

theorem centered_limit {g : ℂ ≃ₜ ℂ} {G : ℕ → ℂ ≃ₜ ℂ}
    (t : Tendsto (fun n => asMap (G n)) atTop (𝓝 (asMap g))) :
    Tendsto (fun n => asMap (centered (G n))) atTop (𝓝 (asMap (centered g))) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have v : Tendsto (fun p : ℕ × ℂ => centered (G p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (centered g x)) :=
    ((t.comp tendsto_fst).eval tendsto_snd).sub ((t.comp tendsto_fst).eval tendsto_const_nhds)
  exact ((((centered g).continuous.tendsto x).comp tendsto_snd).prodMk_nhds v).mono_right (nhds_le_uniformity _)

theorem inverted_limit {g : ℂ ≃ₜ ℂ} {G : ℕ → ℂ ≃ₜ ℂ}
    (t : Tendsto (fun n => asMap (G n)) atTop (𝓝 (asMap g))) :
    Tendsto (fun n => asMap (inverted (G n))) atTop (𝓝 (asMap (inverted g))) := by
  have off : TendstoLocallyUniformlyOn (fun n => ⇑(inverted (G n))) (inverted g) atTop {0}ᶜ := by
    apply isOpen_compl_singleton.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro x hx
    have nz : x ≠ 0 := hx
    have v : Tendsto (fun p : ℕ × ℂ => inverted (G p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (inverted g x)) :=
      (((centered_limit t).comp tendsto_fst).eval (tendsto_snd.inv₀ nz)).inv₀
        (center_ne g (inv_ne_zero nz))
    exact ((((inverted g).continuous.tendsto x).comp tendsto_snd).prodMk_nhds v).mono_right (nhds_le_uniformity _)
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,Metric.tendstoLocallyUniformly_iff]
  intro ε ep x
  by_cases h : x = 0
  · subst x
    obtain ⟨r,rp,hr⟩ := nhds_basis_closedBall.mem_iff.mp
      ((inverted g).continuous.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (inverted g 0) (show 0 < ε/3 by positivity)))
    have small (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : dist (inverted g z) 0 < ε/3 := by
      simpa using (mem_ball.mp (hr hz))
    have u := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere (0:ℂ) r)).mp (off.mono (by
        intro z hz; show z ≠ 0; rintro rfl; simp [rp.ne] at hz))
    refine ⟨closedBall 0 r,closedBall_mem_nhds _ rp,?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp u (ε/3) (by positivity)] with n hn
    let f := inverted (G n)
    obtain ⟨z,hz,m⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn
      ⟨0,mem_closedBall_self rp.le⟩ (f.continuous.dist (continuous_const (y:= (0:ℂ)))).continuousOn
    have zs : z ∈ sphere (0:ℂ) r := by
      apply mem_sphere.mpr
      refine (mem_closedBall.mp hz).eq_or_lt.resolve_right fun h => ?_
      have sub : f '' ball 0 r ⊆ closedBall 0 (dist (f z) 0) := by
        rintro _ ⟨y,hy,rfl⟩
        exact m (ball_subset_closedBall hy)
      have bad := interior_maximal sub (f.isOpenMap _ isOpen_ball) (mem_image_of_mem f h)
      rw [interior_closedBall',mem_ball] at bad
      exact bad.false
    intro y hy
    change dist (inverted g y) (f y) < ε
    have b : dist (f y) 0 ≤ dist (f z) 0 := m hy
    have e : dist (inverted g z) (f z) < ε/3 := hn z zs
    linarith [small z hz,small y hy,dist_triangle_right (inverted g y) (f y) 0,
      dist_triangle_left (f z) 0 (inverted g z)]
  obtain ⟨s,hs,l⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp off ε ep x h
  rw [isOpen_compl_singleton.nhdsWithin_eq (show x ∈ ({0} : Set ℂ)ᶜ from h)] at hs
  exact ⟨s,hs,l⟩

end Quasiconformal.AhlforsBers
end
