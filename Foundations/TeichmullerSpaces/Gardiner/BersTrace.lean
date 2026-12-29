/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.CoverSheets
public import Foundations.TeichmullerSpaces.Gardiner.HolomorphicArea

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor Surface.Beltrami
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

abbrev Fiber (x : M.X) := {z : ℂ // z ∈ Collar.halfPlane ∧ H.projection z = x}

def traceTerm (k : ℂ → ℂ) (e : Coordinate M.X) (z : ℂ) : ℂ :=
  k z / deriv (e.val ∘ H.projection) z ^ 2

/-- The intrinsic trace coefficient is indexed by the entire fiber,
independently of the enumeration or evenly covered neighborhood. -/
def traceCoeff (k : ℂ → ℂ) (e : Coordinate M.X) (y : ℂ) : ℂ := by
  classical
  exact if y ∈ H.regularTarget e then ∑' z : H.Fiber (e.val.symm y), H.traceTerm k e z.val else 0

theorem traceCoeff_zero (k : ℂ → ℂ) (e : Coordinate M.X) (y : ℂ)
    (hy : y ∉ H.regularTarget e) : H.traceCoeff k e y = 0 := by
  classical
  exact ite_eq_right hy

/-- Relate the inverse derivative of the full covering to the derivative
of each local inverse branch by the holomorphic chain rule. -/
theorem sheet_deriv (e : Coordinate M.X) {ι : Type} {U : Set ℂ}
    (B : InverseSheets ι U Collar.halfPlane) (sub : U ⊆ H.regularTarget e)
    (comm : ∀ i, EqOn (H.projection ∘ B.branch i) e.val.symm U)
    (i : ι) {y : ℂ} (hy : y ∈ U) :
    deriv (e.val ∘ H.projection) (B.branch i y) * deriv (B.branch i) y = 1 := by
  let : IsManifold 𝓘(ℂ) 1 M.X := IsManifold.of_le (n := ω) le_top
  have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have he : H.projection (B.branch i y) ∈ e.val.source := by
    rw [show H.projection (B.branch i y) = e.val.symm y from comm i hy]
    exact e.val.map_target (sub hy).1
  have d : DifferentiableAt ℂ (e.val ∘ H.projection) (B.branch i y) :=
    mdifferentiableAt_iff_differentiableAt.mp ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property he).comp _
      (H.projection_holomorphic.mdifferentiableAt (op.mem_nhds (B.maps i hy))))
  have h := (d.hasDerivAt.comp y ((B.hol i).differentiableAt
    (B.open_base.mem_nhds hy)).hasDerivAt).deriv
  have eq : ((e.val ∘ H.projection) ∘ B.branch i) =ᶠ[𝓝 y] id := by
    filter_upwards [B.open_base.eventually_mem hy] with v hv
    change e.val (H.projection (B.branch i v)) = v
    rw [show H.projection (B.branch i v) = e.val.symm v from comm i hv,e.val.right_inv (sub hv).1]
  rw [eq.deriv_eq,deriv_id] at h
  exact h.symm

/-- The global fiber sum is exactly the local normally convergent series. -/
theorem traceCoeff_local (k : ℂ → ℂ) (e : Coordinate M.X) {ι : Type} {U : Set ℂ}
    (B : InverseSheets ι U Collar.halfPlane) (sub : U ⊆ H.regularTarget e)
    (comm : ∀ i, EqOn (H.projection ∘ B.branch i) e.val.symm U)
    (onto : ∀ z ∈ Collar.halfPlane, ∀ y ∈ U, H.projection z = e.val.symm y →
       ∃ i, B.branch i y = z) :
    EqOn (H.traceCoeff k e) (B.trace k) U := by
  classical
  intro y hy
  let f (i : ι) : H.Fiber (e.val.symm y) := ⟨B.branch i y,B.maps i hy,comm i hy⟩
  have inj : Injective f := by
    intro i j eq
    by_contra ne
    exact (Set.disjoint_left.mp (B.disjoint ne)) ⟨y,hy,rfl⟩ ⟨y,hy,congrArg Subtype.val eq |>.symm⟩
  have surj : Surjective f := by
    intro z
    obtain ⟨i,hi⟩ := onto z.val z.property.1 y hy z.property.2
    exact ⟨i,Subtype.ext hi⟩
  let E := Equiv.ofBijective f ⟨inj,surj⟩
  rw [traceCoeff,ite_eq_left (sub hy),← E.tsum_eq]
  apply tsum_congr
  intro i
  have eq := H.sheet_deriv e B sub comm i hy
  have nz : deriv (e.val ∘ H.projection) (B.branch i y) ≠ 0 := by
    intro h
    rw [h,zero_mul] at eq
    exact zero_ne_one eq
  have h : deriv (B.branch i) y = (deriv (e.val ∘ H.projection) (B.branch i y))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact eq)
  change k (B.branch i y) / deriv (e.val ∘ H.projection) (B.branch i y)^2 = B.term k i y
  rw [InverseSheets.term,h,inv_pow,div_eq_mul_inv]

theorem traceCoeff_analytic (fin : P.Finite) (k : ℂ → ℂ)
    (kh : DifferentiableOn ℂ k Collar.halfPlane) (ik : IntegrableOn k Collar.halfPlane)
    (e : Coordinate M.X) {y : ℂ} (hy : y ∈ H.regularTarget e) :
    AnalyticAt ℂ (H.traceCoeff k e) y := by
  obtain ⟨U,ι,c,B,mem,sub,comm,onto⟩ := H.coordinate_sheets fin e y hy
  have eq := H.traceCoeff_local k e B sub comm onto
  exact ((B.trace_differentiable k (isOpen_lt continuous_const Complex.continuous_im) kh ik).analyticAt
    (B.open_base.mem_nhds mem)).congr ((B.open_base.eventually_mem mem).mono (fun z hz => (eq hz).symm))

/-- This is the trace of the Bers kernel in every ordinary surface chart. -/
theorem bersTrace_analytic (fin : P.Finite) {w : ℂ} (hw : w.im < 0)
    (e : Coordinate M.X) {y : ℂ} (hy : y ∈ H.regularTarget e) :
    AnalyticAt ℂ (H.traceCoeff (bersKernel w) e) y :=
  H.traceCoeff_analytic fin _ (bersKernel_hol hw) (bersKernel_integrable hw) e hy


/-- The trace satisfies the quadratic tensor transition rule; both
sums are over the identical fiber and the multiplier is independent
of the sheet. -/
theorem traceCoeff_overlap (k : ℂ → ℂ) (e f : Coordinate M.X) (x : M.X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (hp : x ∉ M.f '' P) :
    H.traceCoeff k e (e.val x) = H.traceCoeff k f (f.val x) *
      deriv (f.val ∘ e.val.symm) (e.val x)^2 := by
  classical
  let : IsManifold 𝓘(ℂ) 1 M.X := IsManifold.of_le (n := ω) le_top
  have ee : e.val x ∈ H.regularTarget e := ⟨e.val.map_source he, by
    change e.val.symm (e.val x) ∉ M.f '' P
    rwa [e.val.left_inv he]⟩
  have ff : f.val x ∈ H.regularTarget f := ⟨f.val.map_source hf, by
    change f.val.symm (f.val x) ∉ M.f '' P
    rwa [f.val.left_inv hf]⟩
  rw [traceCoeff,ite_eq_left ee,traceCoeff,ite_eq_left ff,e.val.left_inv he,f.val.left_inv hf,← tsum_mul_right]
  apply tsum_congr
  intro z
  let a := e.val ∘ H.projection
  let b := f.val ∘ H.projection
  let t := f.val ∘ e.val.symm
  let u := e.val ∘ f.val.symm
  have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have dp := H.projection_holomorphic.mdifferentiableAt (op.mem_nhds z.property.1)
  have he' : H.projection z.val ∈ e.val.source := z.property.2.symm ▸ he
  have da : DifferentiableAt ℂ a z.val := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property he').comp _ dp)
  have dt : DifferentiableAt ℂ t (e.val x) := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) f.property (by rwa [e.val.left_inv he])).comp _
      (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (e.val.map_source he)))
  have du : DifferentiableAt ℂ u (f.val x) := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property (by rwa [f.val.left_inv hf])).comp _
      (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) f.property (f.val.map_source hf)))
  have tx : t (e.val x) = f.val x := congrArg f.val (e.val.left_inv he)
  have ut : u ∘ t =ᶠ[𝓝 (e.val x)] id := by
    have ev : ∀ᶠ v in 𝓝 (e.val x), v ∈ e.val.target ∧ e.val.symm v ∈ f.val.source := by
      refine (e.val.open_target.eventually_mem (e.val.map_source he)).and ?_
      exact (e.val.continuousOn_symm.continuousAt (e.val.open_target.mem_nhds (e.val.map_source he)))
        (by rw [e.val.left_inv he]; exact f.val.open_source.eventually_mem hf)
    filter_upwards [ev] with v hv
    change e.val (f.val.symm (f.val (e.val.symm v))) = v
    rw [f.val.left_inv hv.2,e.val.right_inv hv.1]
  have tne : deriv t (e.val x) ≠ 0 := by
    have q := ((tx ▸ du : DifferentiableAt ℂ u (t (e.val x))).hasDerivAt.comp _ dt.hasDerivAt).deriv
    rw [ut.deriv_eq,deriv_id] at q
    intro hz
    rw [hz,mul_zero] at q
    exact one_ne_zero q
  have eq : b =ᶠ[𝓝 z.val] t ∘ a := by
    filter_upwards [dp.continuousAt (e.val.open_source.eventually_mem he')] with v hv
    exact congrArg f.val (e.val.left_inv hv).symm
  have az : a z.val = e.val x := congrArg e.val z.property.2
  have dv := eq.deriv_eq
  rw [deriv_comp _ (az ▸ dt) da,az] at dv
  change k z.val / deriv a z.val^2 = k z.val / deriv b z.val^2 * deriv t (e.val x)^2
  rw [dv,mul_pow]
  by_cases hn : deriv a z.val = 0
  · simp [hn]
  · field_simp

end HyperbolicMotionData
end Teichmuller.Gardiner
end
