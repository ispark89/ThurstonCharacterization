/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Isotopy.Tent
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
/-! # Comparing isotopies by their label paths

A compact path of distinct points has a uniform separation radius.
For any sufficiently close second path, the tent construction aligns
the two configurations at every time. If their endpoints agree, this
correction is the identity at both ends. -/

open Surface Thurston Thurston.Sphere Set Filter Topology Metric
open scoped Thurston.Sphere OnePoint Manifold unitInterval
noncomputable section
namespace Surface.Tent
variable {ι : Type} [Fintype ι]

theorem uniform_radius (p : C(I, ι → ℂ)) (inj : ∀ t, Function.Injective (p t)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t i j, i ≠ j → R ≤ dist (p t i) (p t j) := by
  have h : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ i j, i ≠ j → ∀ t, r ≤ dist (p t i) (p t j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have cd : Continuous (fun t : I => dist (p t i) (p t j)) := by fun_prop
    obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn univ_nonempty cd.continuousOn
    filter_upwards [gt_mem_nhds (dist_pos.mpr ((inj s).ne e))] with r hr
    exact fun _ t => hr.le.trans (hs (mem_univ t))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨R,hr,b⟩ := (pos.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R,hr,fun t i j e => b i j e t⟩

theorem close (p : C(I, ι → ℂ)) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ q in 𝓝 p, ∀ t, size (q t - p t) < R := by
  have cont : Continuous (fun q : C(I, ι → ℂ) => ∑ _i : ι, ‖q - p‖) := by fun_prop
  have v : ∑ _i : ι, ‖p - p‖ < R := by simpa
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds v)] with q h
  intro t
  exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
    (norm_le_pi_norm (q t - p t) i).trans ((q-p).norm_coe_le_norm t)) h

theorem moving (p d : C(I, ι → ℂ)) {R : ℝ} (sm : ∀ t, size (d t) < R) :
    Continuous (fun z : I × Y => maps (p z.1) R (d z.1) z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  induction x using OnePoint.rec with
  | infty =>
    let K := OnePoint.some '' closedBall (0:ℂ) (R+‖p‖)
    have op : IsOpen Kᶜ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have mem : ∞ ∈ Kᶜ := fun ⟨_,_,e⟩ => OnePoint.coe_ne_infty _ e
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (op.eventually_mem mem)] with z hz
    apply fixed
    rintro ⟨w,hw,eq⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    apply hz
    refine ⟨w,mem_closedBall.mpr ?_,eq⟩
    rw [dist_zero_right]
    have bound : ‖p z.1 i‖ ≤ ‖p‖ := (norm_le_pi_norm _ _).trans (p.norm_coe_le_norm _)
    exact (norm_le_norm_sub_add w _).trans (add_le_add (by rw [← dist_eq_norm];exact hi) bound)
  | coe w =>
    have sw : (w : Y) ∈ south.source := by rw [south_source]; exact OnePoint.coe_ne_infty _
    have ca : ContinuousAt (fun z : I × Y => plane (p z.1) R (d z.1) (south z.2)) (t,(w : Y)) := by
      have cc : ContinuousAt (fun z : I × Y => south z.2) (t,(w : Y)) :=
        (south.continuousAt sw).comp (f := Prod.snd) continuous_snd.continuousAt
      have h : Continuous (fun z : I × ℂ => plane (p z.1) R (d z.1) z.2) := by
        unfold plane tent
        fun_prop
      exact h.continuousAt.comp (continuous_fst.continuousAt.prodMk_nhds cc)
    apply (OnePoint.continuous_coe.continuousAt.comp ca).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (south.open_source.eventually_mem sw)]
      with z hz
    obtain ⟨u,hu⟩ := OnePoint.ne_infty_iff_exists.mp (show z.2 ≠ ∞ by
      change z.2 ∈ south.source at hz; rwa [south_source] at hz)
    change maps (p z.1) R (d z.1) z.2 = ((plane (p z.1) R (d z.1) (south z.2)) : Y)
    rw [← hu,south_coe,affine _ (sm _)]

theorem correct (p : C(I, ι → ℂ)) (inj : ∀ t, Function.Injective (p t)) :
    ∀ᶠ q in 𝓝 p, q 0 = p 0 → q 1 = p 1 →
      ∃ g : I → Y ≃ₜ Y, Continuous (fun z : I × Y => g z.1 z.2) ∧
        g 0 = Homeomorph.refl Y ∧ g 1 = Homeomorph.refl Y ∧ (∀ t, g t ∞ = ∞) ∧
        ∀ t i, g t (p t i) = ((q t i):Y) := by
  obtain ⟨R,hr,sep⟩ := uniform_radius p inj
  filter_upwards [close p hr] with q near
  intro e f
  let d := q-p
  refine ⟨fun t => maps (p t) R (d t),moving p d near,?_,?_,fun _ => infinity _ _ _,?_⟩
  · dsimp only; rw [show d 0 = 0 from sub_eq_zero.mpr e,zero]
  · dsimp only; rw [show d 1 = 0 from sub_eq_zero.mpr f,zero]
  · intro t i
    simpa [d,Pi.sub_apply] using place (sep t) (near t) i

theorem inverse_path {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (a : I → X ≃ₜ Y) (ha : Continuous (fun z : I × X => a z.1 z.2)) :
    Continuous (fun z : I × Y => (a z.1).symm z.2) := by
  let e : I × X ≃ I × Y :=
    ⟨fun z => (z.1,a z.1 z.2),fun z => (z.1,(a z.1).symm z.2),by intro x; simp,
      by intro x; simp⟩
  have c : Continuous e := continuous_fst.prodMk ha
  exact continuous_snd.comp c.continuous_symm_of_equiv_compact_to_t2

theorem relative_path {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {P : Set X} {a b : I → X ≃ₜ Y} (start : a 0 = b 0)
    (ha : Continuous (fun z : I × X => a z.1 z.2))
    (hb : Continuous (fun z : I × X => b z.1 z.2))
    (agree : ∀ t, ∀ x ∈ P, a t x = b t x) :
    SurfaceIsotopicRel (a 1).toContinuousMap (b 1).toContinuousMap P := by
  let H (t : I) := ((b t).trans (a t).symm).trans (a 1)
  have c : Continuous (fun z : I × X => H z.1 z.2) :=
    (a 1).continuous.comp ((inverse_path a ha).comp (continuous_fst.prodMk hb))
  let F : ContinuousMap.HomotopyRel (a 1).toContinuousMap (b 1).toContinuousMap P :=
    { toFun := fun z => H z.1 z.2
      continuous_toFun := c
      map_zero_left := by intro x; simp [H,start]
      map_one_left := by intro x; simp [H]
      prop' := by
        intro t x hx
        change a 1 ((a t).symm (b t x)) = a 1 x
        rw [← agree t x hx,Homeomorph.symm_apply_apply] }
  exact ⟨F,fun t => (H t).isHomeomorph⟩

end Surface.Tent
end
