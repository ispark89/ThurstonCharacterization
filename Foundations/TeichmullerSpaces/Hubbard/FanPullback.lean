/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FanGerms
public import Foundations.TeichmullerSpaces.Hubbard.GlobalMid

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat RiemannSurface.Flat.ConeFan
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
namespace Fan
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {P : Set X} {q : QuadraticDifferential P} {p : X} (L : LocalFan q p) {r K : ℝ}

open FlagCone
omit [IsManifold 𝓘(ℂ) ω X] in
theorem inverse_chart (kp : 0 < K) (lt : 2*r < L.R) :
    ∃ g : Model L.order → X, ContinuousOn g (patch L.order K r) ∧
      ∀ z ∈ patch L.order K r, g z ∈ domain L r ∧ toCone L K r (g z) = z := by
  classical
  let A := atlas L kp lt
  let g := fun v => if h : v ∈ patch L.order K r then (A.symm ⟨v,h⟩).val else p
  have eq (v : ↥(patch L.order K r)) : g v.val = (A.symm v).val := by simp [g]
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · exact (continuous_subtypeVal.comp A.symm.continuous).congr fun v => (eq v).symm
  intro z hz
  rw [eq ⟨z,hz⟩]
  exact ⟨(A.symm _).property,congrArg Subtype.val (A.apply_symm_apply ⟨z,hz⟩)⟩

omit [IsManifold 𝓘(ℂ) ω X] in
theorem pullback (kp : 0 < K) (rp : 0 < r) (lt : 2*r < L.R) :
    ∃ (d : X → X → ℝ) (m : X → X → X) (U : Set X), U ∈ 𝓝 p ∧ LocalMid d m U ∧
      U ⊆ interior (domain L (r/2)) ∧ U ⊆ interior (domain L r) ∧
      ∀ x ∈ U, ∀ y ∈ U, d x y = dist (toCone L K r x) (toCone L K r y) ∧
        toCone L K r (m x y) = mid (toCone L K r x) (toCone L K r y) ∧ m x y ∈ domain L r := by
  let f := toCone L K r
  have fc := cone_continuous L kp lt
  have fi := (cone_bij L kp lt).injOn
  obtain ⟨g,gc,ginv⟩ := inverse_chart L kp lt
  have cp : f p = faceVec K (0 : Axis L.order) 0 := by
    simpa only [L.apex] using cone_face L kp lt 0 (z := 0) (by simp [square,rp.le])
  have hn : patch L.order K r ∈ 𝓝 (f p) := by rw [cp]; exact cover_vec kp rp
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp hn
  let U := (interior (domain L (r/2)) ∩ interior (domain L r)) ∩ f ⁻¹' Metric.ball (f p) ε
  have pn := apex_nhds L rp
  have un : U ∈ 𝓝 p :=
    inter_mem (inter_mem (interior_mem_nhds.mpr (apex_nhds L (half_pos rp)))
      (interior_mem_nhds.mpr pn)) (fc.continuousAt pn (Metric.ball_mem_nhds _ ep))
  have inn : U ⊆ domain L r := fun _ h => interior_subset h.1.2
  let d := fun x y => dist (f x) (f y)
  let m := fun x y => g (mid (f x) (f y))
  have back (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      d x y = dist (f x) (f y) ∧ f (m x y) = mid (f x) (f y) ∧ m x y ∈ domain L r := by
    have b : mid (f x) (f y) ∈ Metric.ball (f p) ε := by
      have lim := mid_dist_le (f x) (f y) (f p) (f p)
      rw [mid_self] at lim
      have dx : dist (f x) (f p) < ε := hx.2
      have dy : dist (f y) (f p) < ε := hy.2
      exact lim.trans_lt (by linarith)
    exact ⟨rfl,(ginv _ (sub b)).2,(ginv _ (sub b)).1⟩
  refine ⟨d,m,U,un,?_,fun _ h => h.1.1,fun _ h => h.1.2,back⟩
  constructor
  · exact fun _ _ _ _ => dist_nonneg
  · exact fun _ _ => dist_self _
  · exact fun _ _ _ _ => dist_comm _ _
  · exact fun _ hx _ hy ne => dist_pos.mpr fun e => ne (fi (inn hx) (inn hy) e)
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    have ca : ContinuousAt f a := fc.continuousAt (mem_interior_iff_mem_nhds.mp ha.1.2)
    have cb : ContinuousAt f b := fc.continuousAt (mem_interior_iff_mem_nhds.mp hb.1.2)
    apply ContinuousAt.continuousWithinAt
    exact (ca.tendsto.comp (continuous_fst.tendsto (a,b))).dist (cb.tendsto.comp (continuous_snd.tendsto (a,b)))
  · intro x hx
    have ct : ContinuousAt f x := fc.continuousAt (mem_interior_iff_mem_nhds.mp hx.1.2)
    have n : patch L.order K r ∈ 𝓝 (mid (f x) (f x)) := by
      rw [mid_self]
      exact mem_of_superset (Metric.isOpen_ball.mem_nhds hx.2) sub
    have pair : ContinuousAt (fun z : X × X => (f z.1,f z.2)) (x,x) :=
      (ct.tendsto.comp (continuous_fst.tendsto (x,x))).prodMk_nhds (ct.tendsto.comp (continuous_snd.tendsto (x,x)))
    have tm := (continuous_mid.tendsto (f x,f x)).comp pair.tendsto
    exact (gc.continuousAt n).tendsto.comp tm
  · exact fun _ _ _ _ _ _ => dist_triangle _ _ _
  · intro x hx
    exact fi (back x hx x hx).2.2 (inn hx) ((back x hx x hx).2.1.trans (mid_self _))
  intro a ha b hb c hc e he
  unfold d
  rw [(back a ha b hb).2.1,(back c hc e he).2.1]
  exact mid_dist_le _ _ _ _
end Fan
end Teichmuller.Hubbard
