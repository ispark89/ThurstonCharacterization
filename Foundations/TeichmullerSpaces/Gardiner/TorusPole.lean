/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SphericalExistence
public import Foundations.RiemannSurfaces.Flat.SingularChart
@[expose] public section
open Set Filter Topology Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner.Torus
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {T : ℂ → X}

omit [T2Space X] [CompactSpace X] in
theorem away (cov : IsCoveringMap T) : ∀ᶠ z in 𝓝[≠] (0:ℂ), T z ≠ T 0 := by
  have d : IsDiscrete (T ⁻¹' {T 0}) :=
    isDiscrete_iff_discreteTopology.mpr (cov _).discreteTopology_fiber
  have a := isDiscrete_iff_nhdsNE.mp d 0 (by simp)
  rwa [← compl_compl (T ⁻¹' {T 0}),← Filter.mem_iff_inf_principal_compl] at a

theorem elliptic_const (cov : IsCoveringMap T) (onto : Surjective T)
    (tr : ∀ a, T a = T 0 → ∀ z, T (z-a) = T z)
    (f : ℂ → ℂ) (per : ∀ z w, T z = T w → f z = f w)
    (an : ∀ z, T z ≠ T 0 → AnalyticAt ℂ f z)
    (g : ℂ → ℂ) (ag : AnalyticAt ℂ g 0) (eq : f =ᶠ[𝓝[≠] 0] g) :
    ∀ z, T z ≠ T 0 → f z = g 0 := by
  classical
  let F (z : ℂ) := if T z = T 0 then g 0 else f z
  have p (z w : ℂ) (h : T z = T w) : F z = F w := by simp only [F,h,per z w h]
  have a : AnalyticAt ℂ F 0 := by
    apply ag.congr
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [eq,away cov] with z e n
      simp [F,n,e]
    · simp [F]
  have d : Differentiable ℂ F := by
    intro z
    by_cases hz : T z = T 0
    · have h : F = fun w => F (w-z) := funext fun w => p _ _ (tr z hz w).symm
      have u : DifferentiableAt ℂ F (z-z) := by simpa using a.differentiableAt
      exact (u.comp (f := fun w => w-z) z (differentiableAt_id.sub_const z)).congr_of_eventuallyEq (EventuallyEq.of_eq h)
    · apply (an z hz).differentiableAt.congr_of_eventuallyEq
      filter_upwards [cov.continuous.continuousAt.eventually_ne hz] with w hw
      exact ite_eq_right hw
  let G := F ∘ invFun T
  have e : G ∘ T = F := funext fun z => p _ _ (rightInverse_invFun onto (T z))
  have c : Continuous G := (cov.isOpenMap.isQuotientMap cov.continuous onto).continuous_iff.mpr
    (e.symm ▸ d.continuous)
  have b : Bornology.IsBounded (range F) := by
    rw [← e]
    exact (isCompact_range c).isBounded.subset (range_comp_subset_range _ _)
  intro z hz
  simpa [F,hz] using d.apply_eq_apply_of_bounded b z 0

theorem riccati_root {f : ℂ → ℂ} {a r : ℂ} (an : AnalyticAt ℂ f a)
    (eq : ∀ᶠ z in 𝓝 a, deriv f z + f z ^ 2 = r ^ 2) (ha : f a = r) :
    f =ᶠ[𝓝 a] fun _ => r := by
  obtain ⟨g,ag,_,dg⟩ := RiemannSurface.Flat.analytic_primitive_at (an.add (analyticAt_const (v := r)))
  let H (z : ℂ) := (f z - r) * Complex.exp (g z)
  have d : ∀ᶠ z in 𝓝 a, HasDerivAt H 0 z := by
    filter_upwards [an.eventually_analyticAt,ag.eventually_analyticAt,eq,dg] with z h k e l
    have t := (h.differentiableAt.hasDerivAt.sub_const r).mul k.differentiableAt.hasDerivAt.cexp
    rw [l,show deriv f z = r^2 - f z^2 by linear_combination e] at t
    convert t using 1
    dsimp
    ring
  obtain ⟨s,sp,u⟩ := Metric.eventually_nhds_iff.mp d
  filter_upwards [ball_mem_nhds a sp] with z hz
  have e : H z = H a := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a s).isPreconnected
    (fun _ h => (u h).differentiableAt.differentiableWithinAt) (fun _ h => (u h).deriv)
    hz (mem_ball_self sp)
  simpa [H,ha,Complex.exp_ne_zero,sub_eq_zero] using e

/-- A meromorphic function on a compact translation quotient cannot
have a single simple pole. Normalize its principal and constant terms. -/
theorem no_pole (cov : IsCoveringMap T) (onto : Surjective T)
    (tr : ∀ a b, T a = T b → ∀ z, T (z+(b-a)) = T z)
    (F : ℂ → ℂ) (per : ∀ z w, T z = T w → F z = F w)
    (an : ∀ z, T z ≠ T 0 → AnalyticAt ℂ F z)
    (u : ℂ → ℂ) (au : AnalyticAt ℂ u 0)
    (eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), z * F z = u z) : u 0 = 0 := by
  by_contra hn
  have shift (a : ℂ) (ha : T a = T 0) (z : ℂ) : T (z-a) = T z := by
    simpa [sub_eq_add_neg] using tr a 0 ha z
  let h (z : ℂ) := (dslope u 0 z - dslope u 0 0) / u 0
  let f (z : ℂ) := (F z - dslope u 0 0) / u 0
  have ah : AnalyticAt ℂ h 0 := ((au.dslope 0).sub analyticAt_const).div analyticAt_const hn
  have h0 : h 0 = 0 := by simp [h]
  have af (z : ℂ) (hz : T z ≠ T 0) : AnalyticAt ℂ f z :=
    ((an z hz).sub analyticAt_const).div analyticAt_const hn
  have pf (z w : ℂ) (e : T z = T w) : f z = f w := by simp only [f,per _ _ e]
  have germ : f =ᶠ[𝓝[≠] 0] fun z => z⁻¹ + h z := by
    filter_upwards [eq,self_mem_nhdsWithin] with z e n
    have nz : z ≠ 0 := n
    unfold f h
    rw [dslope_of_ne _ nz,slope_def_module,smul_eq_mul,sub_zero,← e]
    field_simp
    ring
  let G (z : ℂ) := deriv f z + f z ^ 2
  let g (z : ℂ) := deriv h z + 2 * dslope h 0 z + h z ^ 2
  have ag : AnalyticAt ℂ g 0 := (ah.deriv.add (analyticAt_const.mul (ah.dslope 0))).add (ah.pow 2)
  have pg (z w : ℂ) (e : T z = T w) : G z = G w := by
    have a : f = fun t => f (t+(w-z)) := funext fun t => pf _ _ (tr z w e t).symm
    have b := congrArg (fun l : ℂ → ℂ => deriv l z) a
    rw [deriv_comp_add_const,show z+(w-z)=w by ring] at b
    simp only [G,b,pf z w e]
  have eg : G =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [((eventually_nhdsWithin_iff.mp germ).eventually_nhds).filter_mono nhdsWithin_le_nhds,
      ah.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z l az n
    have nz : z ≠ 0 := n
    have a : f =ᶠ[𝓝 z] fun t => t⁻¹ + h t := by
      filter_upwards [l,isOpen_compl_singleton.mem_nhds n] with w hw m using hw m
    have b := ((hasDerivAt_id' z).inv nz).add az.differentiableAt.hasDerivAt
    unfold G g
    rw [a.eq_of_nhds,(b.congr_of_eventuallyEq a).deriv,dslope_of_ne _ nz,slope_def_module,
      smul_eq_mul,sub_zero,h0]
    field_simp
    ring
  have const := elliptic_const cov onto shift G pg (fun z hz =>
    (af z hz).deriv.add ((af z hz).pow 2)) g ag eg
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) (by decide : 0 < 2)
  let D := (T ⁻¹' {T 0})ᶜ
  have op : IsOpen D := (isClosed_singleton.preimage cov.continuous).isOpen_compl
  have d : IsDiscrete (T ⁻¹' {T 0}) :=
    isDiscrete_iff_discreteTopology.mpr (cov _).discreteTopology_fiber
  have con := ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete d).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  let v (z : ℂ) := 1 + z * (h z - r)
  have av : AnalyticAt ℂ v 0 := analyticAt_const.add (analyticAt_id.mul (ah.sub analyticAt_const))
  have vn : v 0 ≠ 0 := by simp [v]
  have ve : ∀ᶠ z in 𝓝[≠] (0:ℂ), v z ≠ 0 ∧ z * (f z - r) = v z := by
    filter_upwards [germ,self_mem_nhdsWithin,
      (av.continuousAt.eventually_ne vn).filter_mono nhdsWithin_le_nhds] with z e n a
    refine ⟨a,?_⟩
    have nz : z ≠ 0 := n
    rw [e]; unfold v; field_simp; ring
  have nr (z : ℂ) (hz : T z ≠ T 0) : f z ≠ r := by
    intro bad
    have a := riccati_root (af z hz) (r := r)
      (by filter_upwards [op.mem_nhds (show z ∈ D from hz)] with t ht
          exact (const t ht).trans hr.symm) bad
    have b := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (show AnalyticOnNhd ℂ f D from fun t ht => af t ht) analyticOnNhd_const
      con.isPreconnected (show z ∈ D from hz) a
    obtain ⟨w,⟨n,e⟩,m⟩ := (ve.and (away cov)).exists
    exact n (by rw [← e,b (show w ∈ D from m),sub_self,mul_zero])
  have c := elliptic_const cov onto shift (fun z => (f z - r)⁻¹)
    (fun z w e => by rw [pf z w e])
    (fun z hz => ((af z hz).sub analyticAt_const).inv (sub_ne_zero.mpr (nr z hz)))
    (fun z => z / v z) (analyticAt_id.div av vn) (by
      filter_upwards [ve,away cov] with z e m
      exact (eq_div_iff e.1).mpr (by rw [← e.2]; field_simp [sub_ne_zero.mpr (nr z m)]))
  obtain ⟨z,hz⟩ := (away cov).exists
  exact inv_ne_zero (sub_ne_zero.mpr (nr z hz)) ((c z hz).trans (zero_div _))

end Teichmuller.Gardiner.Torus
end
