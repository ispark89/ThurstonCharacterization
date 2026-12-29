/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.TorusPole
@[expose] public section
open Set Filter Topology Function Surface Surface.FiniteType Quasiconformal.Rings
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner.Torus
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {T : ℂ → X}

private theorem coord_diff {g : ℂ → X} {z : ℂ} (dg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (e : Coordinate X) (hz : g z ∈ e.val.source) : DifferentiableAt ℂ (e.val ∘ g) z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hz).comp z dg)

def liftQ (T : ℂ → X) (q : QuadraticDifferential {T 0}) (z : ℂ) : ℂ :=
  let b : Coordinate X := ⟨chartAt ℂ (T z),chart_mem_atlas _ _⟩
  q.coeff b (b.val (T z)) * deriv (b.val ∘ T) z ^ 2

theorem lift_eq (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) (q : QuadraticDifferential {T 0})
    (e : Coordinate X) {z : ℂ} (he : T z ∈ e.val.source) (n : T z ≠ T 0) :
    liftQ T q z = q.coeff e (e.val (T z)) * deriv (e.val ∘ T) z ^ 2 := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let b : Coordinate X := ⟨chartAt ℂ (T z),chart_mem_atlas _ _⟩
  have hb : T z ∈ b.val.source := mem_chart_source _ _
  have d := coord_diff (hol z) e he
  have t := coord_diff
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (e.val.map_source he)) b
    (by rwa [e.val.left_inv he])
  have eq : b.val ∘ T =ᶠ[𝓝 z] (b.val ∘ e.val.symm) ∘ (e.val ∘ T) := by
    filter_upwards [hol.continuous.continuousAt (e.val.open_source.mem_nhds he)] with w hw
    exact congrArg b.val (e.val.left_inv hw).symm
  change q.coeff b _ * deriv (b.val ∘ T) z ^ 2 = _
  rw [eq.deriv_eq,deriv_comp z t d,q.overlap e b _ he hb n,mul_pow,mul_assoc]
  rfl

variable [T2Space X] [CompactSpace X]

theorem removable (cov : IsCoveringMap T) (onto : Surjective T)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) (q : QuadraticDifferential {T 0})
    (e : Coordinate X) (a : ℂ) (ha : a ∈ e.val.target) (hp : e.val.symm a = T 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v a ∧ q.coeff e =ᶠ[𝓝[≠] a] v := by
  have tr := fun z w (p : T z = T w) => plane_cover_translation cov hol p
  have per (z w : ℂ) (p : T z = T w) : liftQ T q z = liftQ T q w := by
    let b : Coordinate X := ⟨chartAt ℂ (T w),chart_mem_atlas _ _⟩
    have h : b.val ∘ T = fun t => (b.val ∘ T) (t+(w-z)) :=
      funext fun t => congrArg b.val (tr z w p t).symm
    have d := congrArg (fun l : ℂ → ℂ => deriv l z) h
    rw [deriv_comp_add_const,show z+(w-z)=w by ring] at d
    let E (x : X) : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩
    change q.coeff (E (T z)) ((E (T z)).val (T z)) * deriv ((E (T z)).val ∘ T) z ^ 2 = _
    rw [p]
    exact congrArg (fun u : ℂ => q.coeff b (b.val (T w)) * u^2) d
  have ac (b : Coordinate X) (z : ℂ) (hz : T z ∈ b.val.source) :
      AnalyticAt ℂ (b.val ∘ T) z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hol.continuous.continuousAt (b.val.open_source.mem_nhds hz)] with w hw
    exact coord_diff (hol w) b hw
  have an (z : ℂ) (n : T z ≠ T 0) : AnalyticAt ℂ (liftQ T q) z := by
    let b : Coordinate X := ⟨chartAt ℂ (T z),chart_mem_atlas _ _⟩
    have hb : T z ∈ b.val.source := mem_chart_source _ _
    have k := ac b z hb
    have l := q.analytic b _ (b.val.map_source hb) (by rw [b.val.left_inv hb]; exact n)
    change AnalyticAt ℂ (q.coeff b) ((b.val ∘ T) z) at l
    apply ((l.comp k).mul (k.deriv.pow 2)).congr
    filter_upwards [hol.continuous.continuousAt (b.val.open_source.mem_nhds hb),
      hol.continuous.continuousAt.eventually_ne n] with w hw m using (lift_eq hol q b hw m).symm
  let c := e.val ∘ T
  have he : T 0 ∈ e.val.source := hp ▸ e.val.map_target ha
  have ce : c 0 = a := by change e.val (T 0) = a; rw [← hp,e.val.right_inv ha]
  have ca : AnalyticAt ℂ c 0 := ac e 0 he
  have near : ∀ᶠ z in 𝓝 (0:ℂ), T z ∈ e.val.source :=
    hol.continuous.continuousAt (e.val.open_source.mem_nhds he)
  obtain ⟨V,vo,vz,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective 0
  have nz : deriv c 0 ≠ 0 := SphereQuadratic.derivative_of_injective ca
    (inter_mem (vo.mem_nhds vz) near) (fun _ i _ j h => inj i.1 j.1 (e.val.injOn i.2 j.2 h))
  obtain ⟨u,au,eq⟩ := q.simple e a ha hp
  have ds : dslope c 0 0 ≠ 0 := by rwa [dslope_same]
  let U (z : ℂ) := u (c z) * deriv c z ^ 2 / dslope c 0 z
  have hu : AnalyticAt ℂ U 0 :=
    (((show AnalyticAt ℂ u (c 0) by rwa [ce]).comp ca).mul (ca.deriv.pow 2)).div (ca.dslope 0) ds
  have hn := no_pole cov onto tr _ per an U hu (by
    filter_upwards [away cov,near.filter_mono nhdsWithin_le_nhds,
      (ca.continuousAt.eventually (by rw [ce]; exact eventually_nhdsWithin_iff.mp eq) :
        ∀ᶠ z in 𝓝 (0:ℂ), c z ≠ a → (c z-a) * q.coeff e (c z) = u (c z)).filter_mono nhdsWithin_le_nhds,
      ((ca.dslope 0).continuousAt.eventually_ne ds).filter_mono nhdsWithin_le_nhds] with z m i l j
    have ne : c z ≠ a := fun h => m (e.val.injOn i he (h.trans ce.symm))
    have b : z * dslope c 0 z = c z - a := by
      simpa [ce,smul_eq_mul] using sub_smul_dslope c 0 z
    unfold U
    rw [lift_eq hol q e i m,← l ne,← b]
    change z * (q.coeff e (c z) * deriv c z ^ 2) = _
    field_simp
    )
  have ua : u a = 0 := by
    unfold U at hn
    rw [ce] at hn
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hn).resolve_right ds)).resolve_right (pow_ne_zero _ nz)
  refine ⟨dslope u a,au.dslope a,?_⟩
  filter_upwards [eq,self_mem_nhdsWithin] with z h n
  have ne : z ≠ a := n
  rw [dslope_of_ne _ ne,slope_def_module,smul_eq_mul,ua,sub_zero,← h,inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]

end Teichmuller.Gardiner.Torus
end
