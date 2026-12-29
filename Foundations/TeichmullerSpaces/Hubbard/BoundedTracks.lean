/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MetricUniqueness
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Order.T5

@[expose] public section
open Set Topology Filter
noncomputable section
namespace Teichmuller.Hubbard

variable {X W : Type} [TopologicalSpace X] [MetricSpace W] {P : Set X}

/-- A local uniform bound on representative lengths, including at punctures.
The representative may be chosen separately for every relative path class. -/
def LocalTrackBound (P : Set X) (E : C(↥(Pᶜ : Set X),W)) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (a b : ↥(Pᶜ : Set X)) (p : Path a b), (∀ t, (p t).val ∈ U) →
      ∃ r : Path a b, p.Homotopic r ∧ (r.map E.continuous).length ≤ ENNReal.ofReal B

variable (E : C(↥(Pᶜ : Set X),W)) (H : C(unitInterval × X, X))

private def trackStep (S : Set X) (s t : unitInterval) (B : ℝ) : Prop :=
  ∀ x ∈ S, ∀ {a b : ↥(Pᶜ : Set X)} (p : Path a b), (∀ u, (p u).val = H (u,x)) →
    ∃ r : Path (p s) (p t), (p.subpath s t).Homotopic r ∧
      (r.map E.continuous).length ≤ ENNReal.ofReal B

private theorem trackStep_mono {S : Set X} {s t : unitInterval} {B C : ℝ}
    (h : trackStep E H S s t B) (le : B ≤ C) : trackStep E H S s t C := by
  intro x hx a b p e
  obtain ⟨r,hr,m⟩ := h x hx p e
  exact ⟨r,hr,m.trans (ENNReal.ofReal_le_ofReal le)⟩

private theorem step_near [CompactSpace X] (loc : LocalTrackBound P E) (s : unitInterval) :
    ∀ᶠ t in 𝓝 s, ∃ B, 0 ≤ B ∧ trackStep E H univ s t B := by
  refine isCompact_univ.induction_on
    (p := fun S => ∀ᶠ t in 𝓝 s, ∃ B, 0 ≤ B ∧ trackStep E H S s t B) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => ⟨0,le_rfl,fun _ h => h.elim⟩
  · intro S T sub h
    filter_upwards [h] with t ht
    obtain ⟨B,bp,b⟩ := ht
    exact ⟨B,bp,fun x hx => b x (sub hx)⟩
  · intro S T hs ht
    filter_upwards [hs,ht] with t u v
    obtain ⟨B,bp,b⟩ := u
    obtain ⟨C,cp,c⟩ := v
    refine ⟨max B C,bp.trans (le_max_left _ _),?_⟩
    rintro x (hx|hx)
    · exact trackStep_mono E H b (le_max_left B C) x hx
    exact trackStep_mono E H c (le_max_right B C) x hx
  intro x _
  obtain ⟨U,un,B,bp,b⟩ := loc (H (s,x))
  obtain ⟨I,hi,V,hv,sub⟩ := mem_prod_iff.mp
    (show H ⁻¹' U ∈ 𝓝 s ×ˢ 𝓝 x by rw [← nhds_prod_eq]; exact H.continuous.continuousAt un)
  refine ⟨V,mem_nhdsWithin_of_mem_nhds hv,?_⟩
  filter_upwards [ordConnectedComponent_mem_nhds.mpr hi] with t ht
  refine ⟨B,bp,?_⟩
  intro y hy a d p e
  apply b
  intro u
  obtain ⟨v,hv,eq⟩ := (p.range_subpath s t) ▸
    (show p.subpath s t u ∈ range (p.subpath s t) from mem_range_self _)
  rw [← eq,e]
  exact sub (a := (v,y)) ⟨ht hv,hy⟩

/-- A compact family of tracks has a common length bound up to relative
homotopy. Compactness is used on the filled surface, while the subpaths
and their replacements live on the punctured surface throughout. -/
theorem bounded_tracks [CompactSpace X] (E : C(↥(Pᶜ : Set X),W)) (loc : LocalTrackBound P E) (H : C(unitInterval × X, X)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ x : ↥(Pᶜ : Set X), ∀ {a b : ↥(Pᶜ : Set X)} (p : Path a b),
      (∀ t, (p t).val = H (t,x.val)) →
      ∃ r : Path a b, p.Homotopic r ∧ (r.map E.continuous).length ≤ ENNReal.ofReal δ := by
  let R := fun s t : unitInterval => ∃ B : ℝ, 0 ≤ B ∧ trackStep E H univ s t B
  let : Std.Symm R := ⟨by
    rintro s t ⟨B,bp,b⟩
    refine ⟨B,bp,?_⟩
    intro x hx u v p e
    obtain ⟨r,hr,m⟩ := b x hx p e
    exact ⟨r.symm,by simpa only [Path.symm_subpath] using hr.symm₂,
      by rw [← Path.map_symm,Path.length_symm]; exact m⟩⟩
  have tr : IsTrans unitInterval R := ⟨by
    rintro s t u ⟨B,bp,b⟩ ⟨C,cp,c⟩
    refine ⟨B+C,add_nonneg bp cp,?_⟩
    intro x hx i j p e
    obtain ⟨r,hr,m⟩ := b x hx p e
    obtain ⟨k,hk,n⟩ := c x hx p e
    refine ⟨r.trans k,(Path.Homotopic.subpath_trans_subpath p s t u).symm.trans (hr.hcomp hk),?_⟩
    rw [Path.map_trans,Path.length_trans,ENNReal.ofReal_add bp cp]
    exact add_le_add m n⟩
  obtain ⟨δ,dp,g⟩ := PreconnectedSpace.induction₂ R (step_near E H loc) tr 0 1
  refine ⟨δ,dp,?_⟩
  intro x a b p e
  obtain ⟨r,hr,m⟩ := g x.val trivial p e
  rw [Path.subpath_zero_one] at hr
  exact ⟨r.cast p.source.symm p.target.symm,hr.pathCast p.source.symm p.target.symm,m⟩

end Teichmuller.Hubbard
