/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Coordinates
public import TeichmullerSpace.Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-! # Passing from the finite-chart orientation test to the full sphere atlas -/
open Surface Topology Filter Set
open scoped OnePoint
namespace Thurston
noncomputable section

variable {S : Type} [TopologicalSpace S]

/-- The ratio of the two displacements admits a logarithm at the missing
point as soon as it does at nearby centres. -/
theorem SameOrientation.fill {a b : OpenPartialHomeomorph S ℂ} {x : S}
    (ax : x ∈ a.source) (bx : x ∈ b.source)
    (h : ∀ᶠ y in 𝓝[≠] x, SameOrientation y a b) : SameOrientation x a b := by
  let k := a.trans (Homeomorph.addRight (-(a x))).toOpenPartialHomeomorph
  have kx : x ∈ k.source := ⟨ax, trivial⟩
  have kz : k x = 0 := add_neg_cancel _
  have kt : (0 : ℂ) ∈ k.target := kz ▸ k.map_source kx
  have ki : k.symm 0 = x := by simpa only [kz] using k.left_inv kx
  let e := k.symm.trans b
  have es : (0 : ℂ) ∈ e.source := ⟨kt, show k.symm 0 ∈ b.source by rwa [ki]⟩
  have ts : Tendsto k.symm (𝓝[≠] 0) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have tr := (k.continuousAt_symm kt).tendsto
      rw [ki] at tr
      exact tr.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (k.open_target.mem_nhds kt)]
      with z hz ht
    exact fun eq => hz (k.symm.injOn ht kt (Eq.trans eq ki.symm))
  obtain ⟨z, cmp, he, ht⟩ := ((nearby_orientation_iff e es).filter_mono
    nhdsWithin_le_nhds |>.and ((ts.eventually h).and
      (eventually_nhdsWithin_of_eventually_nhds (k.open_target.eventually_mem kt)))).exists
  have ho : SameOrientation 0 id e := by
    apply cmp.mpr
    have hs : SameOrientation (k.symm z) k b := by
      obtain ⟨L, hl⟩ := he
      refine ⟨L, ?_⟩
      filter_upwards [hl] with y hy
      refine ⟨hy.1, ?_⟩
      change _ = (a y + -a x - (a (k.symm z) + -a x)) * _
      rw [add_sub_add_right_eq_sub, hy.2]
    refine (hs.chart k.symm ht rfl).congr ?_ .rfl
    filter_upwards [k.open_target.mem_nhds ht] with w hw
    exact k.right_inv hw
  obtain ⟨L, hl⟩ := ho.chart k kx kz
  refine ⟨L, ?_⟩
  filter_upwards [hl, nhdsWithin_le_nhds (k.open_source.mem_nhds kx)] with y hy hm
  refine ⟨hy.1, ?_⟩
  have eq := hy.2
  change b (k.symm (k y)) - b (k.symm (k x)) = (k y - k x) * _ at eq
  rw [k.left_inv hm, k.left_inv kx, kz, sub_zero] at eq
  exact eq

/-- Local logarithm of a nonvanishing function, normalized at the base point. -/
theorem SameOrientation.mul {a b d : S → ℂ} {x : S}
    (hd : ∀ᶠ y in 𝓝 x, ContinuousAt d y) (ne : d x ≠ 0)
    (eq : ∀ᶠ y in 𝓝 x, b y - b x = (a y - a x) * d y) :
    SameOrientation x a b := by
  let r : S → ℂ := fun y => d y / d x
  have hr : ContinuousAt r x := hd.self_of_nhds.div_const _
  have hs : r x ∈ Complex.slitPlane := by
    unfold r
    rw [div_self ne]
    exact Complex.one_mem_slitPlane
  refine ⟨fun y => Complex.log (r y) + Complex.log (d x), ?_⟩
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [hd, eq, hr.eventually (Complex.isOpen_slitPlane.eventually_mem hs)]
    with y h e hy
  refine ⟨((h.div_const (d x)).clog hy).add continuousAt_const, ?_⟩
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hy), Complex.exp_log ne]
  unfold r
  rw [div_mul_cancel₀ _ ne, e]

open Sphere
open scoped Thurston.Sphere
variable [ChartedSpace Plane S]

theorem PositiveMarking.oriented {m : S ≃ₜ Y} (hm : PositiveMarking m) :
    IsOrientationPreservingMarking m := by
  let a := m.toOpenPartialHomeomorph.trans south
  let b := m.toOpenPartialHomeomorph.trans north
  have ha : OrientedChart a := hm
  apply (marking_iff _).mpr
  intro j hj
  change j ∈ ({south, north} : Set _) at hj
  rcases hj with h | h
  · rw [h]; exact ha
  change j = north at h
  subst j
  apply (orientedChart_iff b).mpr
  intro k hk x hx bx
  have aux (y : S) (hy : y ∈ k.source) (by' : y ∈ b.source) (my : m y ≠ ∞) :
      SameOrientation y (toC ∘ k) b := by
    have ay : y ∈ a.source := ⟨trivial, show m y ∈ south.source by rwa [south_source]⟩
    have e (w : S) (hw : w ∈ a.source) : b w = (a w)⁻¹ := by
      have hh : m w ∈ south.source := hw.2
      rw [south_source] at hh
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hh
      change north (m w) = (south (m w))⁻¹
      rw [← hz, north_coe, south_coe]
    have nz : a y ≠ 0 := by
      have hne : m y ≠ ((0 : ℂ) : Y) := by'.2
      intro h
      apply hne
      exact (south.left_inv (show m y ∈ south.source from ay.2)).symm.trans
        (congrArg OnePoint.some h)
    apply ((orientedChart_iff _).mp ha k hk y hy ay).trans
    let d := fun w => -((a w * a y)⁻¹)
    have hn := (a.continuousAt ay).eventually_ne nz
    apply SameOrientation.mul (d := d)
    · filter_upwards [a.open_source.mem_nhds ay, hn] with w hw hne
      exact (((a.continuousAt hw).mul continuousAt_const).inv₀ (mul_ne_zero hne nz)).neg
    · exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero nz nz))
    · filter_upwards [a.open_source.mem_nhds ay, hn] with w hw hne
      rw [e w hw, e y ay]
      unfold d
      field_simp
      ring
  by_cases mx : m x = ∞
  · let c := k.trans frame.symm.toHomeomorph.toOpenPartialHomeomorph
    apply SameOrientation.fill (a := c) (b := b) (x := x) ⟨hx, trivial⟩ bx
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (k.open_source.mem_nhds hx),
      nhdsWithin_le_nhds (b.open_source.mem_nhds bx)] with y hy ky by'
    exact aux y ky by' (fun he => hy (m.injective (he.trans mx.symm)))
  exact aux x hx bx mx

end
end Thurston
