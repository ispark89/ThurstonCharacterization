/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import TeichmullerSpace.ThurstonMap

@[expose] public section

/-! # Local orientations in complex coordinates

On a punctured neighborhood the ratio of the two displacements admits
a continuous logarithm precisely when the displacements are homotopic.
We use the logarithm to transport the orientation and later to lift roots.
-/

open Surface Topology Filter Set
namespace Thurston
noncomputable section

abbrev frame := Complex.orthonormalBasisOneI.repr
abbrev toC (x : Plane) := frame.symm x

variable {X : Type} [TopologicalSpace X]

def SameOrientation (p : X) (u v : X → ℂ) : Prop :=
  ∃ L : X → ℂ, ∀ᶠ y in 𝓝[≠] p, ContinuousAt L y ∧
    v y - v p = (u y - u p) * Complex.exp (L y)

namespace SameOrientation
variable {p : X} {u v w : X → ℂ}

theorem symm (h : SameOrientation p u v) : SameOrientation p v u := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun x => -L x, ?_⟩
  filter_upwards [hL] with y hy
  refine ⟨hy.1.neg, ?_⟩
  rw [hy.2]; simp [mul_assoc, ← Complex.exp_add]

theorem trans (h : SameOrientation p u v) (k : SameOrientation p v w) :
    SameOrientation p u w := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨K, hK⟩ := k
  refine ⟨fun x => L x + K x, ?_⟩
  filter_upwards [hL, hK] with y a b
  exact ⟨a.1.add b.1, by rw [b.2, a.2, mul_assoc, Complex.exp_add]⟩

theorem congr (h : SameOrientation p u v) {u' v' : X → ℂ}
    (a : u =ᶠ[𝓝 p] u') (b : v =ᶠ[𝓝 p] v') : SameOrientation p u' v' := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, ?_⟩
  filter_upwards [hL, a.filter_mono nhdsWithin_le_nhds, b.filter_mono nhdsWithin_le_nhds]
    with y hy ha hb
  exact ⟨hy.1, by rw [← ha, ← hb, ← a.self_of_nhds, ← b.self_of_nhds, hy.2]⟩

theorem precomp {Y : Type} [TopologicalSpace Y] {q : Y} {f : Y → X}
    (h : SameOrientation p u v) (e : f q = p)
    (hc : ∀ᶠ y in 𝓝 q, ContinuousAt f y) (hd : ∀ᶠ y in 𝓝[≠] q, f y ≠ p) :
    SameOrientation q (u ∘ f) (v ∘ f) := by
  subst p
  obtain ⟨L, hL⟩ := h
  have t : Tendsto f (𝓝[≠] q) (𝓝[≠] f q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds, hd⟩
  refine ⟨L ∘ f, ?_⟩
  filter_upwards [t.eventually hL, hc.filter_mono nhdsWithin_le_nhds] with y hy h
  exact ⟨hy.1.comp h, hy.2⟩

theorem chart {Y : Type} [TopologicalSpace Y] (h : SameOrientation p u v)
    (a : OpenPartialHomeomorph Y X) {q : Y} (hq : q ∈ a.source) (e : a q = p) :
    SameOrientation q (u ∘ a) (v ∘ a) := by
  apply h.precomp e
  · exact (a.open_source.eventually_mem hq).mono fun _ hx => a.continuousAt hx
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (a.open_source.mem_nhds hq)]
      with y hy hs
    exact fun he => hy (a.injOn hs hq (he.trans e.symm))

/-- Extract a logarithm from a homotopy of nonzero complex displacements. -/
theorem of_homotopy [T1Space X] {U : Set X} (hU : IsOpen U) (hp : p ∈ U)
    (H : ContinuousMap (unitInterval × ↥(U \ {p})) ℂ)
    (hn : ∀ t y, H (t, y) ≠ 0)
    (h0 : ∀ y, H (0, y) = u y - u p) (h1 : ∀ y, H (1, y) = v y - v p) :
    SameOrientation p u v := by
  classical
  let D := U \ {p}
  let G : ContinuousMap (unitInterval × ↥D) {z : ℂ // z ≠ 0} :=
    ⟨fun r => ⟨H r / H (0, r.2), div_ne_zero (hn _ _) (hn _ _)⟩,
      (H.continuous.div (H.continuous.comp (continuous_const.prodMk continuous_snd))
        (fun r => hn _ _)).subtype_mk _⟩
  let i : ContinuousMap ↥D ℂ := .const _ 0
  have start : ∀ y, G (0, y) = (⟨(i y).exp, Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro y
    apply Subtype.ext
    change H (0, y) / H (0, y) = Complex.exp 0
    rw [div_self (hn _ _), Complex.exp_zero]
  let A := Complex.isCoveringMap_exp.liftHomotopy G i start
  let L : X → ℂ := fun z => if hz : z ∈ D then A (1, ⟨z, hz⟩) else 0
  have he (y : ↥D) : L y = A (1, y) := by simp only [L, dite_eq_left y.property]
  have hc : ContinuousOn L D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : D.domRestrict L = fun y => A (1, y) := funext he
    rw [eq]
    exact A.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨L, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hp)] with z hz hu
  let y : ↥D := ⟨z, hu, hz⟩
  refine ⟨hc.continuousAt ((hU.sdiff isClosed_singleton).mem_nhds y.property), ?_⟩
  have eq : Complex.exp (A (1, y)) = H (1, y) / H (0, y) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts G i start) (1, y))
  change v y - v p = (u y - u p) * Complex.exp (L y)
  rw [he, eq, ← h0, ← h1, mul_div_cancel₀ _ (hn _ _)]

end SameOrientation

theorem orientation_iff (f : OpenPartialHomeomorph Plane Plane) :
    IsOrientationPreserving f ↔ ∀ p ∈ f.source, SameOrientation p toC (toC ∘ f) := by
  constructor
  · intro h p hp
    obtain ⟨U, hU, _, H, he⟩ := h p hp
    obtain ⟨V, hVU, ho, hx⟩ := mem_nhds_iff.mp hU
    let j : ↥(V \ {p}) → ↥(U \ {p}) := fun y => ⟨y.val, hVU y.property.1, y.property.2⟩
    have hj : Continuous j := by unfold j; fun_prop
    let G : ContinuousMap (unitInterval × ↥(V \ {p})) ℂ :=
      ⟨fun r => toC (H (r.1, j r.2)).val, frame.symm.continuous.comp
        (continuous_subtypeVal.comp (H.continuous.comp
          (continuous_fst.prodMk (hj.comp continuous_snd))))⟩
    apply SameOrientation.of_homotopy ho hx G
    · intro t y
      exact fun e => (H (t, j y)).property (frame.symm.injective (e.trans (map_zero _).symm))
    · intro y
      change frame.symm (H (0, j y)).val = _
      rw [(he _).1, map_sub]
    · intro y
      change frame.symm (H (1, j y)).val = _
      rw [(he _).2, map_sub]
      rfl
  · intro h p hp
    obtain ⟨L, hL⟩ := h p hp
    obtain ⟨U, hu, hl⟩ := (eventually_nhdsWithin_iff.mp hL).exists_mem
    let W := U ∩ f.source
    let D := W \ {p}
    have hcont : Continuous (fun y : ↥D => L y) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (hl y y.property.1.1 y.property.2).1.comp continuous_subtypeVal.continuousAt
    let A : unitInterval × ↥D → ℂ := fun r =>
      (toC r.2 - toC p) * Complex.exp ((r.1.val : ℂ) * L r.2)
    have ha : Continuous A := by
      have h1 : Continuous (fun r : unitInterval × ↥D => L r.2) := hcont.comp continuous_snd
      unfold A toC
      apply Continuous.mul ((frame.symm.continuous.comp (continuous_subtypeVal.comp continuous_snd)).sub continuous_const)
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul h1)
    have hn (r : unitInterval × ↥D) : frame (A r) ≠ 0 := by
      have hz : toC r.2 ≠ toC p := fun e => r.2.property.2 (frame.symm.injective e)
      exact fun e => (mul_ne_zero (sub_ne_zero.mpr hz) (Complex.exp_ne_zero _))
        (frame.injective (e.trans (map_zero _).symm))
    refine ⟨W, inter_mem hu (f.open_source.mem_nhds hp), inter_subset_right, ⟨fun r => ⟨frame (A r), hn r⟩, (frame.continuous.comp ha).subtype_mk _⟩, ?_⟩
    intro y
    change frame (A (0, y)) = y.val - p ∧ frame (A (1, y)) = f y.val - f p
    constructor
    · simp only [A, show (0 : unitInterval).val = 0 from rfl, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, toC, map_sub, LinearIsometryEquiv.apply_symm_apply]
    · have e := (hl y y.property.1.1 y.property.2).2
      change toC (f y) - toC (f p) = _ at e
      simp only [A, show (1 : unitInterval).val = 1 from rfl, Complex.ofReal_one, one_mul, ← e]
      simp only [toC, map_sub, LinearIsometryEquiv.apply_symm_apply]

/-- Check an oriented coordinate directly on the surface, before composing
with the inverse of each reference chart. -/
theorem orientedChart_iff [ChartedSpace Plane X] (c : OpenPartialHomeomorph X ℂ) :
    OrientedChart c ↔ ∀ a ∈ atlas Plane X, ∀ x ∈ a.source, x ∈ c.source →
      SameOrientation x (toC ∘ a) c := by
  let e := frame.toHomeomorph.toOpenPartialHomeomorph
  constructor
  · intro h a ha x hx hc
    have hm : a x ∈ (a.symm.trans (c.trans e)).source :=
      ⟨a.map_source hx, by change a.symm (a x) ∈ (c.trans e).source; rw [a.left_inv hx]; exact ⟨hc, trivial⟩⟩
    have hs := (orientation_iff _).mp (h a ha) _ hm
    refine (hs.chart a hx rfl).congr .rfl ?_
    filter_upwards [a.open_source.mem_nhds hx] with z hz
    change frame.symm (frame (c (a.symm (a z)))) = c z
    rw [a.left_inv hz, frame.symm_apply_apply]
  · intro h a ha
    apply (orientation_iff _).mpr
    intro p hp
    have ap : p ∈ a.target := hp.1
    have cp : a.symm p ∈ c.source := hp.2.1
    have hs := (h a ha _ (a.map_target ap) cp).chart a.symm ap rfl
    refine hs.congr ?_ ?_
    · filter_upwards [a.open_target.mem_nhds ap] with z hz
      exact congrArg toC (a.right_inv hz)
    · exact Eventually.of_forall fun z => (frame.symm_apply_apply (c (a.symm z))).symm

end
end Thurston
