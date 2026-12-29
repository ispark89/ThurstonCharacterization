/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeakPasting
public import Foundations.Quasiconformal.Tensor.PreferredBounds
public import Foundations.Quasiconformal.Weyl.ChartRatio
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
open Surface Surface.FiniteType
/-! # A compatible tensor for a fixed oriented quasiconformal homeomorphism

Finite holomorphic parameters are regular almost everywhere. In each
target chart the ring bound gives an almost everywhere differentiable
map and a common bound on its Beltrami ratio. The ratios agree on
overlaps even when the real derivative vanishes. -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere OnePoint ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami SphereQuadratic

/-- A finite holomorphic parameter is regular outside a countable set.
This is used to pull back a planar a.e. equation. -/
theorem regular_ae {D : Set ℂ} (op : IsOpen D) {h : ℂ → ℂ}
    (dh : DifferentiableOn ℂ h D) (fin : ∀ x, (D ∩ h ⁻¹' {x}).Finite) :
    ∀ᵐ z : ℂ, z ∈ D → deriv h z ≠ 0 := by
  apply (ae_restrict_iff' op.measurableSet).mp
  apply ae_restrict_le_codiscreteWithin op.measurableSet
  apply eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr
  intro x hx
  rcases (dh.analyticAt (op.mem_nhds hx)).deriv.eventually_eq_zero_or_eventually_ne_zero with h0|hn
  · obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp ((op.eventually_mem hx).and h0)
    have incl : Metric.ball x r ⊆ D := fun z hz => (sub hz).1
    have con {z : ℂ} (hz : z ∈ Metric.ball x r) : h z = h x :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
        (dh.mono incl) (fun w hw => (sub hw).2) hz (Metric.mem_ball_self rp)
    exact ((infinite_of_mem_nhds x (Metric.ball_mem_nhds x rp))
      ((fin (h x)).subset fun z hz => ⟨incl hz,con hz⟩)).elim
  exact hn.mono fun _ hne _ => hne

open Weyl

private theorem ae_local {ι : Type} {U : ι → Set ℂ} {D : Set ℂ} {P : ℂ → Prop}
    (op : ∀ i, IsOpen (U i)) (cover : ∀ z ∈ D, ∃ i, z ∈ U i)
    (loc : ∀ i, ∀ᵐ z : ℂ, z ∈ U i → P z) : ∀ᵐ z : ℂ, z ∈ D → P z := by
  rcases isEmpty_or_nonempty ι with empty|inh
  · exact Eventually.of_forall fun z hz => isEmptyElim (cover z hz).choose
  obtain ⟨a,cov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i)).indexed_countable_subcover
    U op Subset.rfl
  filter_upwards [ae_all_iff.mpr (fun n => loc (a n))] with z hz zd
  obtain ⟨n,hn⟩ := mem_iUnion.mp (cov (mem_iUnion.mpr (cover z zd)))
  exact hz n hn

private theorem pull_differential (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    dz (L.comp (scale a)) = dz L * a ∧ dbar (L.comp (scale a)) = dbar L * conj a := by
  let R (x : Y) := ((south x * a : ℂ) : Y)
  have d : localDeriv R ((0 : ℂ) : Y) = a := by
    simp only [localDeriv,R,chart_coe,south_symm,south_coe]
    simp
  have e := wirtinger_comp L R 0
  rw [AreaFormula.jac,d] at e
  exact e

private theorem pull_bound_at {f g h : ℂ → ℂ} {z : ℂ} {k : ℝ}
    (fbound : bound k f (h z)) (dh : DifferentiableAt ℂ h z)
    (e : g =ᶠ[𝓝 z] f ∘ h) : bound k g z := by
  have d : HasFDerivAt h (scale (deriv h z)) z := dh.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have a := (fbound.1.hasFDerivAt.comp z d).congr_of_eventuallyEq e
  refine ⟨a.differentiableAt,?_⟩
  rw [a.fderiv,(pull_differential _ _).1,(pull_differential _ _).2,norm_mul,
    Complex.norm_conj,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right fbound.2 (norm_nonneg _)

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z]

omit [T2Space X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem param_bounds (u : X ≃ₜ Z) {k : ℝ}
    (bd : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      u ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      bound k (chartAt ℂ y ∘ u ∘ (chartAt ℂ x).symm) z)
    (p : Param X) (y : Z) :
    ∀ᵐ z : ℂ, z ∈ p.U → u (p.f z) ∈ (chartAt ℂ y).source →
      bound k (chartAt ℂ y ∘ u ∘ p.f) z := by
  let V (x : X) := p.U ∩ p.f ⁻¹' (chartAt ℂ x).source
  have op (x : X) : IsOpen (V x) :=
    p.hol.continuousOn.isOpen_inter_preimage p.op (chartAt ℂ x).open_source
  apply ae_local op (fun z hz => ⟨p.f z,hz,mem_chart_source _ _⟩)
  intro x
  let a := chartAt ℂ x
  let h := a ∘ p.f
  have dh : DifferentiableOn ℂ h (V x) := by
    let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
    intro z hz
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ)) x).mdifferentiableAt hz.2).comp z
        (p.hol.mdifferentiableAt (p.op.mem_nhds hz.1)))).differentiableWithinAt
  have eq (z : ℂ) (hz : z ∈ V x) : a.symm (h z) = p.f z := a.left_inv hz.2
  have fin (w : ℂ) : (V x ∩ h ⁻¹' {w}).Finite := by
    apply (p.fin (a.symm w)).subset
    rintro z ⟨hz,he⟩
    exact ⟨hz.1,(eq z hz).symm.trans (congrArg a.symm (show h z = w from he))⟩
  filter_upwards [regular_ae (op x) dh fin,
    ae_preimage_on_regular h (ae_iff.mp (bd x y))] with z reg good hz hy
  have d := (dh.analyticAt ((op x).mem_nhds hz)).hasStrictDerivAt
  have h₁ := not_not.mp (good ⟨_,d,reg hz⟩)
  have h₂ := h₁ (a.map_source hz.2) (by rw [show a.symm (h z) = p.f z from eq z hz]; exact hy)
  apply pull_bound_at h₂ d.hasDerivAt.differentiableAt
  filter_upwards [(op x).eventually_mem hz] with w hw
  exact congrArg ((chartAt ℂ y) ∘ u) (eq w hw).symm

def quotient (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dbar (fderiv ℝ f z) / dz (fderiv ℝ f z)

private theorem bounded_ratio {k : ℝ} (hk : 0 ≤ k) {f : ℂ → ℂ} {z : ℂ}
    (h : bound k f z) : ‖quotient f z‖ ≤ k ∧
    dbar (fderiv ℝ f z) = quotient f z * dz (fderiv ℝ f z) := by
  unfold quotient
  rw [norm_div]
  by_cases e : dz (fderiv ℝ f z) = 0
  · have b := h.2
    rw [e,norm_zero,mul_zero] at b
    simp [e,norm_le_zero_iff.mp b,hk]
  exact ⟨(div_le_iff₀ (norm_pos_iff.mpr e)).mpr h.2,(div_mul_cancel₀ _ e).symm⟩

theorem bounded_extension {D : Set ℂ} (op : IsOpen D) {f : ℂ → ℂ} (mf : Measurable f)
    {k : ℝ} (hk : 0 ≤ k) (bd : ∀ᵐ z : ℂ, z ∈ D → ‖f z‖ ≤ k) :
    ∃ m : Planar, ‖m‖ ≤ k ∧ (∀ᵐ z : ℂ, z ∉ D → m z = 0) ∧
      ∀ᵐ z : ℂ, z ∈ D → m z = f z := by
  let g := D.indicator f
  have e : ∀ᵐ z : ℂ, ‖g z‖ ≤ k := by
    filter_upwards [bd] with z b
    by_cases h : z ∈ D
    · simpa [g,h] using b h
    simpa [g,h] using hk
  have lp : MemLp g ⊤ volume := memLp_top_of_bound
    (mf.indicator op.measurableSet).aestronglyMeasurable k e
  refine ⟨lp.toLp g,Lp.norm_le_of_ae_bound_top hk ?_,?_,?_⟩
  · filter_upwards [lp.coeFn_toLp,e] with z hz h using hz.symm ▸ h
  · filter_upwards [lp.coeFn_toLp] with z hz h using hz.trans (indicator_of_notMem h _)
  · filter_upwards [lp.coeFn_toLp] with z hz h using hz.trans (indicator_of_mem h _)

theorem measurable_quotient (f : ℂ → ℂ) : Measurable (quotient f) := by
  have m := measurable_fderiv ℝ f
  have a (w : ℂ) : Measurable (fun z => fderiv ℝ f z w) :=
    (show Continuous (fun L : ℂ →L[ℝ] ℂ => L w) by fun_prop).measurable.comp m
  exact (((a 1).add ((a _).const_mul _)).div_const _).div
    (((a 1).sub ((a _).const_mul _)).div_const _)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
private theorem param_quotient {k : ℝ} (hk : 0 ≤ k) (lt : k < 1)
    (u : X ≃ₜ Z) (p : Param X)
    (bd : ∀ y : Z, ∀ᵐ z : ℂ, z ∈ p.U → u (p.f z) ∈ (chartAt ℂ y).source →
      bound k (chartAt ℂ y ∘ u ∘ p.f) z) :
    ∃ m : Planar, ‖m‖ ≤ k ∧ (∀ᵐ z : ℂ, z ∉ p.U → m z = 0) ∧
      ∀ y : Z, ∀ᵐ z : ℂ, z ∈ p.U → u (p.f z) ∈ (chartAt ℂ y).source →
        m z = quotient (chartAt ℂ y ∘ u ∘ p.f) z := by
  let w := u ∘ p.f
  let F (y : Z) := chartAt ℂ y ∘ w
  let V (y : Z) := p.U ∩ w ⁻¹' (chartAt ℂ y).source
  have cw : ContinuousOn w p.U := u.continuous.comp_continuousOn p.hol.continuousOn
  have op (y : Z) : IsOpen (V y) := cw.isOpen_inter_preimage p.op (chartAt ℂ y).open_source
  have est (y : Z) : ∀ᵐ z : ℂ, z ∈ V y → ‖quotient (F y) z‖ ≤ k :=
    (bd y).mono fun _ b hz => (bounded_ratio hk (b hz.1 hz.2)).1
  choose m low _off eq using fun y =>
    bounded_extension (op y) (measurable_quotient (F y)) hk (est y)
  obtain ⟨ν,hν,h⟩ := glue_coefficient op hk lt low (by
    intro i j
    filter_upwards [eq i,eq j,bd i,bd j] with z ei ej bi bj hi hj
    rw [ei hi,ej hj]
    exact chart_ratio (cw.continuousAt (p.op.mem_nhds hi.1)) false i j hi.2 hj.2
      (bi hi.1 hi.2).1 (bj hj.1 hj.2).1)
  obtain ⟨a,ha,off,onD⟩ := bounded_extension p.op
    (Lp.stronglyMeasurable ν.val).measurable hk ((ae_bound ν.val).mono fun _ h _ => h.trans hν)
  refine ⟨a,ha,off,fun y => ?_⟩
  filter_upwards [onD,h y,eq y] with z az hz e zd zy
  exact (az zd).trans ((hz ⟨zd,zy⟩).trans (e ⟨zd,zy⟩))

private theorem quotient_comp {f g h : ℂ → ℂ} {z : ℂ}
    (df : DifferentiableAt ℝ f (h z)) (dh : DifferentiableAt ℂ h z)
    (e : g =ᶠ[𝓝 z] f ∘ h) :
    quotient g z = quotient f (h z) * conj (deriv h z) / deriv h z := by
  have d : HasFDerivAt h (scale (deriv h z)) z := dh.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  unfold quotient
  rw [((df.hasFDerivAt.comp z d).congr_of_eventuallyEq e).fderiv,
    (pull_differential _ _).1,(pull_differential _ _).2,div_mul_eq_mul_div,div_div]

omit [T2Space X] [T2Space Z] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z] in
private theorem quotient_compatible (u : X ≃ₜ Z) (m : Ambient X)
    (off : ∀ p : Param X, ∀ᵐ z : ℂ, z ∉ p.U → m p z = 0)
    (eq : ∀ (p : Param X) (y : Z), ∀ᵐ z : ℂ, z ∈ p.U → u (p.f z) ∈ (chartAt ℂ y).source →
      DifferentiableAt ℝ (chartAt ℂ y ∘ u ∘ p.f) z ∧
      m p z = quotient (chartAt ℂ y ∘ u ∘ p.f) z) : Compatible m := by
  refine ⟨off,?_⟩
  intro p q D op sub h dh range comp
  have fin (x : ℂ) : (D ∩ h ⁻¹' {x}).Finite := by
    apply (p.fin (q.f x)).subset
    rintro z ⟨hz,he⟩
    exact ⟨sub hz,(comp hz).trans (congrArg q.f (show h z = x from he))⟩
  let V (y : Z) := D ∩ (u ∘ p.f) ⁻¹' (chartAt ℂ y).source
  have cw := u.continuous.comp_continuousOn (p.hol.continuousOn.mono sub)
  have o (y : Z) : IsOpen (V y) := cw.isOpen_inter_preimage op (chartAt ℂ y).open_source
  apply ae_local o (fun z hz => ⟨u (p.f z),hz,mem_chart_source _ _⟩)
  intro y
  filter_upwards [regular_ae op dh fin,eq p y,
    ae_preimage_on_regular h (ae_iff.mp (eq q y))] with z reg ep pull hz
  have d := (dh.analyticAt (op.mem_nhds hz.1)).hasStrictDerivAt
  have eq' := not_not.mp (pull ⟨_,d,reg hz.1⟩)
  have zy : u (p.f z) ∈ (chartAt ℂ y).source := hz.2
  have qy := eq' (range hz.1) (by rw [comp hz.1] at zy; exact zy)
  rw [(ep (sub hz.1) zy).2,qy.2]
  apply quotient_comp qy.1 d.hasDerivAt.differentiableAt
  filter_upwards [op.eventually_mem hz.1] with w hw
  exact congrArg ((chartAt ℂ y) ∘ u) (comp hw)

omit [T2Space X] in
/-- Construct the coefficient with any uniform bound already established
in the preferred charts. In particular the optimal pointwise ring
estimate can be used instead of a qualitative estimate. -/
theorem fixed_tensor_of_preferred_bounds (u : X ≃ₜ Z) {K k : ℝ} (q : RingQC K u)
    (hk : 0 ≤ k) (lt : k < 1)
    (d : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      u ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      bound k (chartAt ℂ y ∘ u ∘ (chartAt ℂ x).symm) z) :
    ∃ m : Ball X, ‖m.val‖ ≤ k ∧ Solves m u := by
  have bd := param_bounds u d
  choose a n off eq using fun p => param_quotient hk lt u p (bd p)
  let m : Ambient X := BoundedContinuousFunction.ofNormedAddCommGroup a
    continuous_of_discreteTopology k n
  have cm : Compatible m := quotient_compatible u m off (by
    intro p y
    filter_upwards [bd p y,eq p y] with z diff e hz hy
    exact ⟨(diff hz hy).1,e hz hy⟩)
  have bm : ‖m‖ ≤ k := (BoundedContinuousFunction.norm_le hk).mpr
    (show ∀ p, ‖m p‖ ≤ k from n)
  refine ⟨⟨m,cm,bm.trans_lt lt⟩,bm,⟨K,q⟩,?_⟩
  intro p y
  filter_upwards [bd p y,eq p y] with z diff e hz hy
  refine ⟨(diff hz hy).1,?_⟩
  have sol := (bounded_ratio hk (diff hz hy)).2
  rw [← e hz hy] at sol
  exact sol

/-- A fixed orientation-preserving ring quasiconformal homeomorphism has a
compatible Beltrami tensor in the open unit ball. The proof is local and
requires neither a parameter family nor any dependence on a parameter. -/
theorem fixed_tensor (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (u : X ≃ₜ Z) (orient : IsOrientationPreservingMarking (b.trans u))
    {K : ℝ} (q : RingQC K u) : ∃ m : Ball X, Solves m u := by
  obtain ⟨k,hk,lt,d⟩ := preferred_bounds b pos u orient q
  obtain ⟨m,_,sol⟩ := fixed_tensor_of_preferred_bounds u q hk lt d
  exact ⟨m,sol⟩

end Quasiconformal.Tensor
end
