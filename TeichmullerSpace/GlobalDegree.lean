/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.ThurstonMap
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
/-! # Deriving the global degree from local power coordinates

A punctured fiber near a branch value contributes exactly the local degree
in each sufficiently small coordinate neighborhood. Compactness prevents
any additional sheets from appearing. No postcritical finiteness assumption
is needed for the degree formula.
-/

open Surface Topology Filter Set Polynomial
namespace Thurston.PowerModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    {f : S → S} {x : S} {d : ℕ} {e : S → ℕ}

theorem continuousAt (h : PowerModel f x d) : ContinuousAt f x := by
  obtain ⟨_, a, b, _, _, ax, bx, _, _, ha⟩ := h
  have ht : a x ^ d ∈ b.target := ha.self_of_nhds.2.2 ▸ b.map_source bx
  apply ((b.continuousAt_symm ht).comp (f := fun z => a z ^ d)
    ((a.continuousAt ax).pow _)).congr_of_eventuallyEq
  filter_upwards [ha] with z hz
  rw [Function.comp_apply, ← hz.2.2, b.left_inv hz.2.1]

theorem continuous (model : ∀ z, PowerModel f z (e z)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun z => (model z).continuousAt

theorem discrete_fiber (model : ∀ z, PowerModel f z (e z)) (y : S) :
    IsDiscrete (f ⁻¹' {y}) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨hd, a, b, _, _, ax, _, az, bz, ha⟩ := model x
  obtain ⟨U, sub, ho, hu⟩ := mem_nhds_iff.mp ha
  refine ⟨U, ho, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hu, hx⟩)⟩
  rintro z ⟨hz, eq⟩
  obtain ⟨hza, _, he⟩ := sub hz
  have eq' : f z = f x := (show f z = y from eq).trans (show f x = y from hx).symm
  rw [eq', bz] at he
  exact a.injOn hza ax (((pow_eq_zero_iff hd.ne').mp he.symm).trans az.symm)

theorem finite_fiber [T1Space S] [CompactSpace S]
    (model : ∀ z, PowerModel f z (e z)) (y : S) : (f ⁻¹' {y}).Finite :=
  (isClosed_singleton.preimage (continuous model)).isCompact.finite (discrete_fiber model y)

private theorem count_roots (hd : 0 < d) {w : ℂ} (hw : w ≠ 0) :
    {z : ℂ | z ^ d = w}.ncard = d := by
  classical
  have he : {z : ℂ | z ^ d = w} = ↑(nthRoots d w).toFinset := by
    ext z
    simp [mem_nthRoots hd]
  have sep := separable_X_pow_sub_C w (n := d) (by exact_mod_cast hd.ne') hw
  rw [he, Set.ncard_coe_finset, nthRoots, Multiset.toFinset_card_of_nodup (nodup_roots sep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

/-- Inside every prescribed neighborhood, choose one on which all sufficiently
nearby fibers away from the center have exactly d distinct points. -/
theorem local_count (h : PowerModel f x d) {U : Set S} (hu : U ∈ 𝓝 x) :
    ∃ V : Set S, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
      ∀ᶠ t in 𝓝[≠] f x, (V ∩ f ⁻¹' {t}).ncard = d := by
  obtain ⟨hd, a, b, _, _, ax, bx, az, bz, ha⟩ := h
  obtain ⟨V, hs, ho, hv⟩ := mem_nhds_iff.mp (inter_mem hu ha)
  refine ⟨V, hv, ho, hs.trans inter_subset_left, ?_⟩
  have hV : a.target ∩ a.symm ⁻¹' V ∈ 𝓝 (0 : ℂ) := by
    rw [← az]
    have hx := a.map_source ax
    exact inter_mem (a.open_target.mem_nhds hx) ((a.continuousAt_symm hx).tendsto
      (ho.mem_nhds (by rwa [a.left_inv ax])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  have small : ∀ᶠ t in 𝓝 (f x), ‖b t‖ < r ^ d :=
    (b.continuousAt bx).norm.eventually (gt_mem_nhds (by simpa only [bz, norm_zero] using pow_pos hr d))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (b.open_source.mem_nhds bx),
    small.filter_mono nhdsWithin_le_nhds] with t ht bt smallt
  have ne : b t ≠ 0 := fun h => ht (b.injOn bt bx (h.trans bz.symm))
  refine Eq.trans (Set.BijOn.ncard_eq (f := a) ?_) (count_roots hd ne)
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz, eq⟩
    have he := (hs hz).2.2.2
    rw [show f z = t from eq] at he
    exact he.symm
  · exact a.injOn.mono (fun _ hz => (hs hz.1).2.1)
  · intro w hw
    have eq : w ^ d = b t := hw
    have hr' : ‖w‖ < r := lt_of_pow_lt_pow_left₀ d hr.le (by rwa [← norm_pow, eq])
    obtain ⟨wt, wv⟩ := hball (show w ∈ Metric.ball (0 : ℂ) r by simpa only [Metric.mem_ball, dist_zero_right] using hr')
    obtain ⟨_, hsource, he⟩ := (hs wv).2
    rw [a.right_inv wt, eq] at he
    exact ⟨a.symm w, ⟨wv, b.injOn hsource bt he⟩, a.right_inv wt⟩

private theorem nonisolated (h : PowerModel f x d) : (𝓝[≠] f x).NeBot := by
  obtain ⟨_, _, b, _, _, _, bx, _⟩ := h
  have ht : Tendsto b.symm (𝓝[≠] b (f x)) (𝓝[≠] f x) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hs := b.map_source bx
    have hc := b.continuousAt_symm hs
    refine ⟨?_, ?_⟩
    · simpa only [b.left_inv bx] using hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({b (f x)} : Set ℂ)ᶜ))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (b.open_target.mem_nhds hs)]
      with w hw h
    exact fun eq => hw ((b.right_inv h).symm.trans (congrArg b eq))
  exact ht.neBot

/-- A local injectivity neighborhood rules out branching. -/
theorem degree_one_of_injOn (h : PowerModel f x d) {U : Set S}
    (hu : U ∈ 𝓝 x) (hinj : Set.InjOn f U) : d = 1 := by
  have := h.nonisolated
  obtain ⟨V, _, _, hs, hl⟩ := h.local_count hu
  obtain ⟨t, ht⟩ := hl.exists
  have sub : (V ∩ f ⁻¹' {t}).Subsingleton := by
    intro y hy z hz
    exact hinj (hs hy.1) (hs hz.1) ((show f y = t from hy.2).trans (show f z = t from hz.2).symm)
  have := sub.finite.fintype
  exact le_antisymm (ht ▸ (Set.ncard_le_one_iff_subsingleton.mpr sub)) h.1

/-- Outside the center of a local power chart the map is locally injective.
Thus the supplied multiplicities are forced to be one there. -/
theorem eventually_degree_one (model : ∀ z, PowerModel f z (e z)) (x : S) :
    ∀ᶠ y in 𝓝[≠] x, e y = 1 := by
  obtain ⟨hd, a, b, _, _, ax, _, az, _, ha⟩ := model x
  obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp ha
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ho.mem_nhds hx)] with y hy hu
  have ay := (hs hu).1
  have nz : a y ≠ 0 := fun eq => hy (a.injOn ay ax (eq.trans az.symm))
  have der := (hasStrictDerivAt_id (a y)).pow (e x)
  have nd : (e x : ℂ) * id (a y) ^ (e x - 1) * 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ nz)) one_ne_zero
  have ht := der.hasStrictFDerivAt_equiv nd
  let k := ht.toOpenPartialHomeomorph _
  apply (model y).degree_one_of_injOn (U := U ∩ a ⁻¹' k.source)
    (inter_mem (ho.mem_nhds hu) ((a.continuousAt ay).tendsto
      (k.open_source.mem_nhds ht.mem_toOpenPartialHomeomorph_source)))
  rintro v ⟨hv, kv⟩ w ⟨hw, kw⟩ eq
  apply a.injOn (hs hv).1 (hs hw).1
  apply k.injOn kv kw
  change a v ^ e x = a w ^ e x
  rw [← (hs hv).2.2, ← (hs hw).2.2, eq]

theorem finite_critical [CompactSpace S] (model : ∀ z, PowerModel f z (e z)) :
    {z | 1 < e z}.Finite := by
  let U := fun x : S => {y | y ≠ x → e y = 1}
  have hU (x : S) : U x ∈ 𝓝 x :=
    eventually_nhdsWithin_iff.mp (eventually_degree_one model x)
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  apply t.finite_toSet.subset
  intro x hx
  obtain ⟨y, hh⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hy, hv⟩ := Set.mem_iUnion.mp hh
  by_cases he : x = y
  · exact he.symm ▸ hy
  exact False.elim ((ne_of_gt (show 1 < e x from hx)) (hv he))

private theorem degree_le {d' : ℕ} (h : PowerModel f x d) (k : PowerModel f x d') :
    d ≤ d' := by
  have := h.nonisolated
  obtain ⟨V, vx, vo, _, hv⟩ := k.local_count (Filter.univ_mem (f := 𝓝 x))
  obtain ⟨W, _, _, sub, hw⟩ := h.local_count (vo.mem_nhds vx)
  obtain ⟨t, ht, ht'⟩ := (hw.and hv).exists
  rw [← ht, ← ht']
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ sub)
    (Set.finite_of_ncard_ne_zero (ht'.trans_ne k.1.ne'))

/-- The local degree is intrinsic, independent of the power coordinates. -/
theorem unique {d' : ℕ} (h : PowerModel f x d) (k : PowerModel f x d') : d = d' :=
  le_antisymm (degree_le h k) (degree_le k h)

variable [T2Space S] [CompactSpace S]

/-- Count with multiplicity at the specified value. -/
noncomputable def sheetCount (model : ∀ z, PowerModel f z (e z)) (y : S) : ℕ :=
  ∑ x ∈ (finite_fiber model y).toFinset, e x

/-- In a punctured neighborhood of y every fiber has exactly as many distinct
points as there are sheets at y counted with multiplicity. -/
theorem nearby_card (model : ∀ z, PowerModel f z (e z)) (y : S) :
    ∀ᶠ t in 𝓝[≠] y, (f ⁻¹' {t}).ncard = sheetCount model y := by
  classical
  obtain ⟨U, hu, hd⟩ := (finite_fiber model y).t2_separation
  choose V hv ho hs hcount using fun x => (model x).local_count ((hu x).2.mem_nhds (hu x).1)
  let A := (finite_fiber model y).toFinset
  have hm (x : S) : x ∈ A ↔ f x = y := (finite_fiber model y).mem_toFinset
  let W := ⋃ x ∈ A, V x
  have hw : IsOpen W := isOpen_iUnion fun x => isOpen_iUnion fun _ => ho x
  have hy : y ∈ (f '' Wᶜ)ᶜ := by
    rintro ⟨x, hx, eq⟩
    exact hx (Set.mem_biUnion ((hm x).mpr eq) (hv x))
  have near := ((continuous model).isClosedMap _ hw.isClosed_compl).isOpen_compl.mem_nhds hy
  have all : ∀ᶠ t in 𝓝[≠] y, ∀ x ∈ A, (V x ∩ f ⁻¹' {t}).ncard = e x := by
    apply (eventually_all_finset A).mpr
    intro x hx
    rw [← (hm x).mp hx]
    exact hcount x
  filter_upwards [all, nhdsWithin_le_nhds near] with t ht htW
  let B := (finite_fiber model t).toFinset
  let D (x : S) := B.filter (· ∈ V x)
  have eq : B = A.biUnion D := by
    ext z
    rw [Finset.mem_biUnion]
    constructor
    · intro hz
      have zw : z ∈ W := by
        by_contra h
        exact htW ⟨z, h, (finite_fiber model t).mem_toFinset.mp hz⟩
      obtain ⟨x, h'⟩ := Set.mem_iUnion.mp zw
      obtain ⟨hx, h⟩ := Set.mem_iUnion.mp h'
      exact ⟨x, hx, Finset.mem_filter.mpr ⟨hz, h⟩⟩
    · rintro ⟨x, _, hx⟩
      exact (Finset.mem_filter.mp hx).1
  have dis : (↑A : Set S).PairwiseDisjoint D := by
    intro x hx z hz neq
    apply Finset.disjoint_left.mpr
    intro w hwx hwz
    exact Set.disjoint_left.mp (hd ((hm x).mp hx) ((hm z).mp hz) neq)
      (hs x (Finset.mem_filter.mp hwx).2) (hs z (Finset.mem_filter.mp hwz).2)
  rw [Set.ncard_eq_toFinset_card _ (finite_fiber model t)]
  change B.card = ∑ x ∈ A, e x
  rw [eq, Finset.card_biUnion dis]
  apply Finset.sum_congr rfl
  intro x hx
  have coeD : (↑(D x) : Set S) = V x ∩ f ⁻¹' {t} := by
    ext z
    simp only [D, B, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_inter_iff, and_comm]
  rw [← Set.ncard_coe_finset, coeD, ht x hx]

theorem sheetCount_locallyConstant (model : ∀ z, PowerModel f z (e z)) :
    IsLocallyConstant (sheetCount model) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  let C := f '' {z | 1 < e z}
  have away : (C \ {y})ᶜ ∈ 𝓝 y :=
    ((finite_critical model).image f).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [away, eventually_nhdsWithin_iff.mp (nearby_card model y)] with t ht hc
  by_cases he : t = y
  · rw [he]
  rw [← hc he, Set.ncard_eq_toFinset_card _ (finite_fiber model t)]
  unfold sheetCount
  calc
    _ = ∑ _x ∈ (finite_fiber model t).toFinset, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      have ex : f x = t := (finite_fiber model t).mem_toFinset.mp hx
      exact le_antisymm (le_of_not_gt fun h => ht ⟨⟨x, h, ex⟩, he⟩) (model x).1
    _ = _ := by simp

theorem degree_formula [PreconnectedSpace S] (model : ∀ z, PowerModel f z (e z)) (y y₀ : S) :
    ∑ x ∈ (finite_fiber model y).toFinset, e x = sheetCount model y₀ :=
  (sheetCount_locallyConstant model).apply_eq_of_preconnectedSpace y y₀

end Thurston.PowerModel

namespace Thurston.ThurstonMap
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

/-- Construct a Thurston map from the sphere witness, local models, a branch
point and postcritical finiteness. All global covering data are derived. -/
noncomputable def ofPowerModels (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (f : S → S) (e : S → ℕ) (model : ∀ z, PowerModel f z (e z))
    (branched : ∃ z, 1 < e z) (pcf : (postcritical f e).Finite) : ThurstonMap S := by
  let a := sphere.some.symm
  have : T2Space S := a.t2Space
  have : CompactSpace S := a.compactSpace
  have : ConnectedSpace S := a.surjective.connectedSpace a.continuous
  let x := branched.choose
  exact {
    sphere := sphere
    f := f
    continuous := PowerModel.continuous model
    localDegree := e
    model := model
    degree := PowerModel.sheetCount model (f x)
    degree_ge_two := by
      apply le_trans (show 2 ≤ e x from branched.choose_spec)
      exact Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
        ((PowerModel.finite_fiber model (f x)).mem_toFinset.mpr rfl)
    fiber_finite := PowerModel.finite_fiber model
    degree_formula := fun y => PowerModel.degree_formula model y (f x)
    pcf := pcf }

/-- The map determines all the data in the structure. -/
theorem ext_f {F G : ThurstonMap S} (h : F.f = G.f) : F = G := by
  obtain ⟨sp, f, hc, e, hm, d, hd, fin, eq, hp⟩ := F
  obtain ⟨sp', g, hc', e', hm', d', hd', fin', eq', hp'⟩ := G
  change f = g at h
  subst g
  have hh : e = e' := funext fun x => (hm x).unique (hm' x)
  subst e'
  let x := sp.some.symm (0 : ℂ)
  have he : d = d' := (eq x).symm.trans (eq' x)
  subst d'
  rfl

end Thurston.ThurstonMap
