/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
/-! # Removing finitely many points from an open connected planar domain -/

open Set Topology Filter Metric
open scoped OnePoint
namespace Thurston.Jordan

private theorem punctured_ball (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball z r \ {z}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall z r
  have src (x : ℂ) : x ∈ e.source := by simp [e]
  have tgt : e.target = ball z r := OpenPartialHomeomorph.univBall_target z hr
  have zero : e 0 = z := OpenPartialHomeomorph.univBall_apply_zero _ _
  have he : e '' ({0} : Set ℂ)ᶜ = ball z r \ {z} := by
    rw [← tgt]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.map_source (src w), fun h => hw (e.injOn (src w) (src 0)
        ((show e w = z from h).trans zero.symm))⟩
    rintro ⟨hx, hn⟩
    exact ⟨e.symm x, fun h => hn ((e.right_inv hx).symm.trans
      ((congrArg e (show e.symm x = 0 from h)).trans zero)), e.right_inv hx⟩
  rw [← he]
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  exact (isConnected_compl_singleton_of_one_lt_rank rank 0).isPreconnected.image e
    (e.continuousOn.mono fun _ _ => src _)

variable {X : Type*} [TopologicalSpace X] [T1Space X] {U : Set X} {x : X}

private theorem delete_of_neighborhood (h : IsPreconnected U) {V : Set X}
    (hv : IsOpen V) (hx : x ∈ V) (hs : V ⊆ U) (hp : IsPreconnected (V \ {x})) :
    IsPreconnected (U \ {x}) := by
  rintro A B ha hb cover ⟨a, ⟨au, an⟩, aa⟩ ⟨b, ⟨bu, bn⟩, bb⟩
  have sub : V \ {x} ⊆ U \ {x} := fun _ hy => ⟨hs hy.1, hy.2⟩
  by_cases meets : ((V \ {x}) ∩ A).Nonempty
  · have cov : U ⊆ (A ∪ V) ∪ (B \ {x}) := by
      intro y hy
      by_cases e : y = x
      · exact Or.inl (Or.inr (e.symm ▸ hx))
      exact (cover ⟨hy, e⟩).elim (fun m => Or.inl (Or.inl m)) (fun m => Or.inr ⟨m, e⟩)
    obtain ⟨y, yu, ya, yb, yn⟩ := h _ _ (ha.union hv) (hb.sdiff isClosed_singleton)
      cov ⟨a, au, Or.inl aa⟩ ⟨b, bu, bb, bn⟩
    rcases ya with ya | yv
    · exact ⟨y, ⟨yu, yn⟩, ya, yb⟩
    obtain ⟨w, hw, hh⟩ := hp _ _ ha hb (sub.trans cover) meets ⟨y, ⟨yv, yn⟩, yb⟩
    exact ⟨w, sub hw, hh⟩
  · have cov : U ⊆ (A \ {x}) ∪ (B ∪ V) := by
      intro y hy
      by_cases e : y = x
      · exact Or.inr (Or.inr (e.symm ▸ hx))
      exact (cover ⟨hy, e⟩).elim (fun m => Or.inl ⟨m, e⟩) (fun m => Or.inr (Or.inl m))
    obtain ⟨y, yu, ⟨ya, yn⟩, yb⟩ := h _ _ (ha.sdiff isClosed_singleton) (hb.union hv)
      cov ⟨a, au, aa, an⟩ ⟨b, bu, Or.inl bb⟩
    exact ⟨y, ⟨yu, yn⟩, ya, yb.resolve_right fun yv => meets ⟨y, ⟨yv, yn⟩, ya⟩⟩

/-- A planar chart at the removed point suffices. -/
theorem delete_chart (ho : IsOpen U) (h : IsPreconnected U)
    (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source) : IsPreconnected (U \ {x}) := by
  by_cases hu : x ∈ U
  · have he := e.map_source hx
    have near : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
      inter_mem (e.open_target.mem_nhds he) ((e.continuousAt_symm he).tendsto
        (ho.mem_nhds (by rwa [e.left_inv hx])))
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp near
    have sub := hs.trans inter_subset_left
    apply delete_of_neighborhood h
      (e.symm.isOpen_image_of_subset_source Metric.isOpen_ball sub)
      ⟨e x, mem_ball_self hr, e.left_inv hx⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hs hz).2
    · have eq : e.symm '' (ball (e x) r \ {e x}) = e.symm '' ball (e x) r \ {x} := by
        ext y
        constructor
        · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, fun eq => hn ((e.right_inv (sub hw)).symm.trans
            (congrArg e (show e.symm w = x from eq)))⟩
        rintro ⟨⟨w, hw, rfl⟩, hn⟩
        exact ⟨w, ⟨hw, fun he => hn ((congrArg e.symm he).trans (e.left_inv hx))⟩, rfl⟩
      rw [← eq]
      exact (punctured_ball _ hr).image _ (e.symm.continuousOn.mono (sdiff_subset.trans sub))
  rw [Set.sdiff_singleton_eq_self hu]
  exact h

theorem delete_finite {U : Set ℂ} (ho : IsOpen U) (h : IsPreconnected U)
    {K : Set ℂ} (hk : K.Finite) : IsPreconnected (U \ K) := by
  induction K, hk using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert x K _ hk ih =>
    rw [show U \ insert x K = (U \ K) \ {x} by ext; simp; tauto]
    exact delete_chart (ho.sdiff hk.isClosed) ih (Homeomorph.refl ℂ).toOpenPartialHomeomorph trivial

theorem delete_infty {U : Set (OnePoint ℂ)} (ho : IsOpen U) (h : IsPreconnected U) :
    IsPreconnected (OnePoint.some ⁻¹' U : Set ℂ) := by
  have ht := delete_chart ho h Sphere.north (show (∞ : OnePoint ℂ) ∈ Sphere.north.source from
    OnePoint.infty_ne_coe _)
  have sub : U \ {∞} ⊆ range (OnePoint.some : ℂ → OnePoint ℂ) := by
    rw [← OnePoint.compl_infty]
    exact fun _ hx => hx.2
  have hp := ht.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap sub
  simpa [Set.preimage_sdiff] using hp

end Thurston.Jordan
