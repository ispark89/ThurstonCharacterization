/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.ThinCollarRelativeLimit
public import Mathlib.Analysis.Calculus.Implicit

@[expose] public section
open Set Filter Topology Function Surface Surface.FiniteType
open Quasiconformal.Tensor
open scoped Manifold ContDiff ComplexConjugate
open MeasureTheory Surface.Beltrami
noncomputable section
namespace Quasiconformal.Tensor

/-- A biholomorphic change of target preserves the entire coefficient
equation, not just the distortion bound. -/
theorem Solves.postcomp_holomorphic {X Z W : Type}
    [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    [TopologicalSpace W] [T2Space W] [ChartedSpace ℂ W] [IsManifold 𝓘(ℂ) ω W]
    {μ : Ball X} {u : X ≃ₜ Z} (sol : Solves μ u) (v : Z ≃ₜ W)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) v)
    [IsManifold 𝓘(ℂ) ω X] :
    Solves μ (u.trans v) := by
  obtain ⟨K,q⟩ := sol.1
  refine ⟨⟨K,by simpa only [mul_one] using q.trans (Teichmuller.Gardiner.holomorphic_ring_one hol)⟩,?_⟩
  intro p y
  let V (i : Z) := p.U ∩ (u ∘ p.f) ⁻¹' (chartAt ℂ i).source
  have c : ContinuousOn (u ∘ p.f) p.U := u.continuous.comp_continuousOn p.hol.continuousOn
  have op (i : Z) : IsOpen (V i) := c.isOpen_inter_preimage p.op (chartAt ℂ i).open_source
  rcases isEmpty_or_nonempty Z with he|hn
  · exact Eventually.of_forall fun z _ _ => isEmptyElim (u (p.f z))
  obtain ⟨a,cov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, V i)).indexed_countable_subcover
    V op Subset.rfl
  filter_upwards [ae_all_iff.mpr (fun n => sol.2 p (a n))] with z hz zu zy
  obtain ⟨n,hn⟩ := mem_iUnion.mp (cov (mem_iUnion.mpr
      ⟨u (p.f z),zu,mem_chart_source _ _⟩))
  let i := a n
  let f := chartAt ℂ i ∘ u ∘ p.f
  let b := chartAt ℂ y ∘ v ∘ (chartAt ℂ i).symm
  let g := chartAt ℂ y ∘ (u.trans v) ∘ p.f
  have h := hz n zu hn.2
  have db : DifferentiableAt ℂ b (f z) :=
    (Thurston.analyticInCharts (f := v) (p := i) (q := y) (x := u (p.f z)) hol hn.2 zy).differentiableAt
  have eq : g =ᶠ[𝓝 z] b ∘ f := by
    filter_upwards [(c.continuousAt (p.op.mem_nhds zu)).eventually
      ((chartAt ℂ i).open_source.eventually_mem hn.2)] with w hw
    change chartAt ℂ y (v (u (p.f w))) =
      chartAt ℂ y (v ((chartAt ℂ i).symm (chartAt ℂ i (u (p.f w)))))
    change u (p.f w) ∈ (chartAt ℂ i).source at hw
    rw [(chartAt ℂ i).left_inv hw]
  let L := scale (deriv b (f z))
  have der : HasFDerivAt b L (f z) := db.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have d := (der.comp z h.1.hasFDerivAt).congr_of_eventuallyEq eq
  refine ⟨d.differentiableAt,?_⟩
  change dbar (fderiv ℝ g z) = μ.val p z * dz (fderiv ℝ g z)
  have app (w : ℂ) : (L.comp (fderiv ℝ f z)) w = fderiv ℝ f z w * deriv b (f z) := rfl
  have hd : dbar (L.comp (fderiv ℝ f z)) = dbar (fderiv ℝ f z) * deriv b (f z) := by
    simp only [dbar,app]
    ring
  have hz' : dz (L.comp (fderiv ℝ f z)) = dz (fderiv ℝ f z) * deriv b (f z) := by
    simp only [dz,app]
    ring
  rw [d.fderiv,hd,hz',h.2,mul_assoc]

end Quasiconformal.Tensor

namespace Teichmuller.Gardiner

/-- The Banach implicit function theorem integrates every vector in
the kernel of a strictly differentiable finite-dimensional submersion
to a genuine norm-differentiable curve in the fiber, with no use of
an ambient Teichmüller metric. -/
theorem kernel_curve {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : B → E} {L : B →L[ℝ] E}
    (d : HasStrictFDerivAt F L 0) (onto : Surjective L)
    (η : B) (ker : L η = 0) :
    ∃ γ : ℝ → B, γ 0 = 0 ∧ HasDerivAt γ η 0 ∧ ∀ᶠ t in 𝓝 0, F (γ t) = F 0 := by
  let h : L.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto
  let v : L.toLinearMap.ker := ⟨η,ker⟩
  let G := d.implicitFunction F L h (F 0)
  let γ : ℝ → B := G ∘ (ContinuousLinearMap.toSpanSingleton ℝ v)
  have gz : G 0 = 0 := d.implicitFunction_apply_image h
  have dg := d.to_implicitFunction h
  let T : ℝ →L[ℝ] L.toLinearMap.ker := ContinuousLinearMap.toSpanSingleton ℝ v
  have dG : HasFDerivAt G L.toLinearMap.ker.subtypeL (T 0) := by
    rw [map_zero]
    exact dg.hasFDerivAt
  have c : HasDerivAt γ η 0 := by
    have e := (dG.comp (0:ℝ) T.hasFDerivAt).hasDerivAt
    convert e using 1
    change η = (L.toLinearMap.ker.subtypeL) (T 1)
    simp [T,v]
  refine ⟨γ,by simp [γ,gz],c,?_⟩
  have ht : Tendsto (fun t : ℝ => (F 0,t • v)) (𝓝 0) (𝓝 (F 0,0)) := by
    have c₁ : Continuous (fun t : ℝ => (F 0,t • v)) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    simpa only [zero_smul] using c₁.continuousAt.tendsto (x := (0:ℝ))
  exact ht.eventually (d.map_implicitFunction_eq h)

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
    {P : Set S} {M : MarkedRiemannSurface S P}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

omit [CompactSpace S] in
/-- Realize any solution whose deformed marked structure represents
the original Teichmüller class as a marked-trivial self-map, retaining
its exact Beltrami coefficient. -/
theorem markedSolution_of_equivalent_deformation
    (R : MarkedRiemannSurface S P) (μ : Ball M.X)
    (sol : Solves μ (M.f.symm.trans R.f)) (eq : TeichEquivalent R M) :
    ∃ v : MarkedSolution M M, v.μ = μ := by
  obtain ⟨h,hh,_,iso⟩ := eq
  let u := (M.f.symm.trans R.f).trans h
  have us := sol.postcomp_holomorphic h hh
  have e : M.f.trans u = R.f.trans h := by
    ext x
    change h (R.f (M.f.symm (M.f x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have ui : SurfaceIsotopicRel (M.f.trans u).toContinuousMap M.f.toContinuousMap P := by
    rwa [e]
  exact ⟨⟨u,Teichmuller.Hubbard.orientation_of_isotopic ui M.orientation,ui,μ,us⟩,rfl⟩

omit [CompactSpace S] in
/-- Integration follows from a strict, surjective derivative of a local
fiber coordinate. The only geometric premise is that the zero fiber
consists of coefficients of marked-trivial solutions. -/
theorem trivialDirections_of_submersion {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Pairing (tensors M.X) Q) {F : tensors M.X → E}
    {L : tensors M.X →L[ℝ] E}
    (d : HasStrictFDerivAt F L 0) (onto : Surjective L)
    (ker : ∀ η : tensors M.X, D.eval η = 0 → L η = 0)
    (fiber : ∀ᶠ η in 𝓝 (0 : tensors M.X), F η = F 0 →
      ∃ u : MarkedSolution M M, asTensor u.μ = η) : TrivialDirections D := by
  intro η hη ε δ ep dp
  obtain ⟨γ,gz,gder,eq⟩ := kernel_curve d onto η (ker η hη)
  have gcont := gder.continuousAt
  have tend : Tendsto γ (𝓝 0) (𝓝 0) := gz ▸ gcont.tendsto
  have err : ∀ᶠ t : ℝ in 𝓝 0, ‖γ t - (t:ℂ) • η‖ ≤ ε * |t| := by
    have o := gder.isLittleO.bound ep
    filter_upwards [o] with t ht
    rw [show (t:ℂ) • η = t • η from algebraMap_smul ℂ t η]
    simpa only [gz,sub_zero,Real.norm_eq_abs] using ht
  have both := (eq.and (tend.eventually fiber)).and err
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, (F (γ t) = F 0 ∧
    (F (γ t) = F 0 → ∃ u : MarkedSolution M M, asTensor u.μ = γ t)) ∧
    ‖γ t - (t:ℂ) • η‖ ≤ ε * |t| :=
    both.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,all,pt⟩ :=
    ((near.and ((gt_mem_nhds dp).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  have e := all.1.1.1
  have f := all.1.1.2
  have b := all.1.2
  have lt := all.2
  obtain ⟨u,hu⟩ := f e
  refine ⟨t,u,pt,lt.le,?_⟩
  rw [abs_of_pos pt,mul_comm] at b
  rw [hu]
  exact b


omit [CompactSpace S] in
/-- In the zero fiber it suffices to exhibit a solution on a variable
marked target equivalent to the base. No first-variation estimate on
the self-map or coefficient is assumed. -/
theorem trivialDirections_of_deformation_submersion {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Pairing (tensors M.X) Q) {F : tensors M.X → E}
    {L : tensors M.X →L[ℝ] E}
    (d : HasStrictFDerivAt F L 0) (onto : Surjective L)
    (ker : ∀ η : tensors M.X, D.eval η = 0 → L η = 0)
    (fiber : ∀ᶠ η in 𝓝 (0 : tensors M.X), F η = F 0 →
      ∃ R : MarkedRiemannSurface S P,
        Solves (asBall η) (M.f.symm.trans R.f) ∧ TeichEquivalent R M) :
    TrivialDirections D := by
  apply trivialDirections_of_submersion D d onto ker
  have small : ∀ᶠ η : tensors M.X in 𝓝 0, ‖η‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [fiber,small] with η h hs he
  obtain ⟨R,sol,eq⟩ := h he
  obtain ⟨v,hv⟩ := markedSolution_of_equivalent_deformation R (asBall η) sol eq
  refine ⟨v,?_⟩
  rw [hv]
  apply Subtype.ext
  exact asBall_val hs

end Teichmuller.Gardiner
end
