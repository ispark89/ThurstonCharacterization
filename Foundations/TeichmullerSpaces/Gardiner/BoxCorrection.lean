/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.CompactEmbedding
public import Foundations.TeichmullerSpaces.Gardiner.RibbonExtension

@[expose] public section
/-! # Smoothing along a segment by a supported correction

The connector needs regularity and injectivity only on the axis.
Its local embedding near the axis pulls back by the original chart.
The resulting ribbon extends to the whole plane, fixing the exterior
of the open box as germs. -/
open Set Filter Topology
noncomputable section
namespace Teichmuller.Gardiner

/-- A regular connector agrees with the chart near both ends and
runs through its image of the open box between them. -/
def SmoothConnectorData : Prop :=
  ∀ (e : OpenPartialHomeomorph ℂ ℂ),
    {w : ℂ | w.re ∈ Icc (0:ℝ) 1 ∧ |w.im| ≤ 1} ⊆ e.source →
    ChartPositive e 0 → ChartPositive e 1 →
    ∃ q : ℂ → ℂ, q =ᶠ[𝓝 (0:ℂ)] e ∧ q =ᶠ[𝓝 (1:ℂ)] e ∧
      (∀ t ∈ Icc (0:ℝ) 1, ChartPositive q t) ∧
      InjOn (fun t : ℝ => q t) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, q t ∈ e '' {w : ℂ | w.re ∈ Ioo (0:ℝ) 1 ∧ |w.im| < 1}

/-- Realize the regular connector by a topological precomposition
supported in the box. The correction changes no exterior germ. -/
theorem box_correction (conn : SmoothConnectorData) (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : {w : ℂ | w.re ∈ Icc (0:ℝ) 1 ∧ |w.im| ≤ 1} ⊆ e.source)
    (h0 : ChartPositive e 0) (h1 : ChartPositive e 1) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ x ∉ {w : ℂ | w.re ∈ Ioo (0:ℝ) 1 ∧ |w.im| < 1}, ⇑g =ᶠ[𝓝 x] id) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ChartPositive (e ∘ g) t := by
  obtain ⟨q,q0,q1,pos,inj,track⟩ := conn e sub h0 h1
  obtain ⟨h,he,hs⟩ := embedding_near_segment q pos inj
  let p := h.trans e.symm
  have sub' {w : ℂ} (hw : w.re ∈ Ioo (0:ℝ) 1 ∧ |w.im| < 1) : w ∈ e.source :=
    sub ⟨Ioo_subset_Icc_self hw.1,hw.2.le⟩
  have ends {x : ℂ} (hx : x ∈ e.source) (eq : q =ᶠ[𝓝 x] e) :
      h x ∈ e.target ∧ ⇑p =ᶠ[𝓝 x] id := by
    refine ⟨by rw [he,eq.self_of_nhds]; exact e.map_source hx,?_⟩
    filter_upwards [eq,e.open_source.eventually_mem hx] with y hy ey
    change e.symm (h y) = y
    rw [he,hy,e.left_inv ey]
  obtain ⟨t0,f0⟩ := ends (sub (by simp : (0:ℂ) ∈ {w : ℂ | w.re ∈ Icc (0:ℝ) 1 ∧ |w.im| ≤ 1})) q0
  obtain ⟨t1,f1⟩ := ends (sub (by simp : (1:ℂ) ∈ {w : ℂ | w.re ∈ Icc (0:ℝ) 1 ∧ |w.im| ≤ 1})) q1
  have src (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (x:ℂ) ∈ p.source := by
    refine ⟨hs x hx,?_⟩
    change h x ∈ e.target
    rcases hx.1.eq_or_lt with l|l
    · simpa only [← l,Complex.ofReal_zero] using t0
    rcases hx.2.eq_or_lt with r|r
    · simpa only [r,Complex.ofReal_one] using t1
    obtain ⟨w,hw,ew⟩ := track x ⟨l,r⟩
    rw [he,← ew]
    exact e.map_source (sub' hw)
  have inbox (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      0 < (p x).re ∧ (p x).re < 1 ∧ |(p x).im| < 1 := by
    obtain ⟨w,hw,ew⟩ := track x hx
    have pw : p x = w := by
      change e.symm (h x) = w
      rw [he,← ew,e.left_inv (sub' hw)]
    rw [pw]
    exact ⟨hw.1.1,hw.1.2,hw.2⟩
  obtain ⟨g,along,off⟩ := ribbon_extension p src f0 f1 inbox
  refine ⟨g,fun x hx => off x (fun m => hx ⟨⟨m.1,m.2.1⟩,m.2.2⟩),fun t ht => ?_⟩
  apply (pos t ht).congr
  filter_upwards [along t ht,p.open_source.eventually_mem (src t ht)] with y gy hy
  change e (g y) = q y
  rw [gy,← he]
  exact e.right_inv hy.2

end Teichmuller.Gardiner
end
