/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersPackedPairing
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor

/-- Surjectivity of the finite-dimensional Beltrami pairing gives
arbitrary prescribed values at any independent finite family of
cotangent vectors (not just at a basis of the whole cotangent space). -/
theorem Pairing.eval_family_surjective {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (D : Pairing E Q) {ι : Type*} [Finite ι] (q : ι → Q)
    (ind : LinearIndependent ℝ q) :
    Surjective (fun η : E => fun i => D.eval η (q i)) := by
  intro v
  let W := Submodule.span ℝ (range q)
  let b : Module.Basis ι ℝ W := Module.Basis.span ind
  let f : W →L[ℝ] ℝ := (b.constr ℝ v).toContinuousLinearMap
  obtain ⟨l,hl,_⟩ := exists_extension_norm_eq W f
  obtain ⟨η,he⟩ := D.surjective l
  refine ⟨η,funext fun i => ?_⟩
  change D.eval η (q i) = v i
  rw [he,← Module.Basis.coe_span_apply ind i]
  exact (hl (b i)).trans (b.constr_basis ℝ v i)


/-- Any family of vectors in a finite-dimensional space admits a finite
independent subfamily spanning exactly its original span. -/
theorem finite_independent_generators {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ Q] {ι : Type*} (q : ι → Q) :
    ∃ n : ℕ, ∃ j : Fin n → ι,
      LinearIndependent ℝ (q ∘ j) ∧
        Submodule.span ℝ (range (q ∘ j)) = Submodule.span ℝ (range q) := by
  classical
  let W := Submodule.span ℝ (range q)
  let r (i : ι) : W := ⟨q i,Submodule.subset_span (mem_range_self i)⟩
  have hs : Submodule.span ℝ (range r) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff W (fun i => (r i).property)).mpr rfl
  let b := Module.Basis.ofSpan (le_of_eq hs.symm)
  let L := ((linearIndepOn_empty ℝ id).extend (empty_subset (range r)))
  let : Finite L := Module.Finite.finite_basis b
  let : Fintype L := Fintype.ofFinite L
  let e := Fintype.equivFin L
  let b' := b.reindex e
  have sub (i : Fin (Fintype.card L)) : ∃ j, r j = b' i := by
    have h : b' i ∈ range b := ⟨e.symm i, by simp [b']⟩
    exact Module.Basis.ofSpan_subset (le_of_eq hs.symm) h
  choose j hj using sub
  have eq : q ∘ j = W.subtype ∘ b' := by
    funext i
    exact congrArg Subtype.val (hj i)
  refine ⟨_,j,?_,?_⟩
  · rw [eq]
    exact b'.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · rw [eq,range_comp,Submodule.span_image,b'.span_eq,Submodule.map_subtype_top]

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

def bersJet (fin : P.Finite) (w : ℂ) (hw : w.im < 0) :
    letI : Finite (M.f '' P) := fin.image M.f
    Jets.space (M.f '' P) :=
  ⟨(H.bersQuadratic fin w hw).coeff,H.bersQuadratic fin w hw,rfl⟩

theorem bersJet_form (fin : P.Finite) (w : ℂ) (hw : w.im < 0) :
    letI : Finite (M.f '' P) := fin.image M.f
    Jets.form (H.bersJet fin w hw) = H.bersQuadratic fin w hw := by
  let : Finite (M.f '' P) := fin.image M.f
  exact QuadraticDifferential.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr (Jets.coeff (H.bersJet fin w hw))

/-- Finite real evaluations of the actual Schwarzian, with the scale
chosen so that the derivative is exactly the packed pairing. -/
def evaluationMap {n : ℕ} (w : Fin n → ℂ) (η : tensors M.X) : Fin n → ℝ :=
  fun i => (Real.pi/6) * (H.bers η (w i)).re

def evaluationDerivative {n : ℕ} (w : Fin n → ℂ) : tensors M.X →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => (Real.pi/6) •
    (Complex.reCLM.comp ((fderiv ℂ (fun η : tensors M.X => H.bers η (w i)) 0).restrictScalars ℝ)))

theorem evaluationMap_strict {n : ℕ} (w : Fin n → ℂ) (hw : ∀ i, (w i).im < 0) :
    HasStrictFDerivAt (H.evaluationMap w) (H.evaluationDerivative w) 0 := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  have h := (H.bers_analytic 0 (by simp) (w i) (hw i)).hasStrictFDerivAt.restrictScalars ℝ
  exact (Complex.reCLM.hasStrictFDerivAt.comp 0 h).const_smul (Real.pi/6)

theorem evaluationDerivative_pairing (fin : P.Finite) (A : PreferredPacking M.X) (cov : A.Covers)
    {n : ℕ} (w : Fin n → ℂ) (hw : ∀ i, (w i).im < 0) (η : tensors M.X) (i : Fin n) :
    H.evaluationDerivative w η i = A.totalTest η (H.bersQuadratic fin (w i) (hw i)) := by
  change (Real.pi/6) * (fderiv ℂ (fun v : tensors M.X => H.bers v (w i)) 0 η).re = _
  rw [H.bers_pairing_intrinsic fin A cov η (w i) (hw i)]
  field_simp [Real.pi_ne_zero]

/-- Strict differentiability and surjectivity for every independent
finite family of descended Bers test differentials. -/
theorem evaluation_submersion [CompactSpace S] (fin : P.Finite) (A : PreferredPacking M.X)
    (cov : A.Covers) {n : ℕ} (w : Fin n → ℂ) (hw : ∀ i, (w i).im < 0) :
    let B := M.f '' P
    letI : Finite B := fin.image M.f
    letI := Jets.group A cov B
    letI := Jets.normed A cov B
    letI : TopologicalSpace (Jets.space B) := (Jets.group A cov B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
    LinearIndependent ℝ (fun i => H.bersJet fin (w i) (hw i)) →
    HasStrictFDerivAt (H.evaluationMap w) (H.evaluationDerivative w) 0 ∧
      Surjective (H.evaluationDerivative w) := by
  intro B ind
  let : Finite B := fin.image M.f
  let := Jets.group A cov B
  let := Jets.normed A cov B
  let : TopologicalSpace (Jets.space B) := (Jets.group A cov B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
  let : CompactSpace M.X := M.f.compactSpace
  let : FiniteDimensional ℂ (Jets.space B) := Jets.finite_dimensional B
  let : FiniteDimensional ℝ (Jets.space B) := FiniteDimensional.trans ℝ ℂ _
  let C := Jets.model A cov B
  let D := A.pairing (fin.image M.f) C
  refine ⟨H.evaluationMap_strict w hw,?_⟩
  have onto := D.eval_family_surjective _ ind
  intro v
  obtain ⟨η,he⟩ := onto v
  refine ⟨η,funext fun i => ?_⟩
  rw [H.evaluationDerivative_pairing fin A cov w hw]
  have e := congrFun he i
  change A.totalTest η (Jets.form (H.bersJet fin (w i) (hw i))) = v i at e
  rw [H.bersJet_form fin (w i) (hw i)] at e
  exact e


/-- There is always a finite submersion which captures all the real
infinitesimal Bers tests. The selected tests span their entire real
span in the intrinsic quadratic differential space; no assumption
on the dimension of that span is made here. -/
theorem exists_evaluation_submersion [CompactSpace S] (fin : P.Finite)
    (A : PreferredPacking M.X) (cov : A.Covers) :
    ∃ (n : ℕ) (w : Fin n → ℂ) ( _hw : ∀ i, (w i).im < 0),
      HasStrictFDerivAt (H.evaluationMap w) (H.evaluationDerivative w) 0 ∧
      Surjective (H.evaluationDerivative w) ∧
      ∀ η : tensors M.X, H.evaluationDerivative w η = 0 ↔
        ∀ v : ℂ, v.im < 0 →
          (fderiv ℂ (fun ζ : tensors M.X => H.bers ζ v) 0 η).re = 0 := by
  let B := M.f '' P
  let : Finite B := fin.image M.f
  let := Jets.group A cov B
  let := Jets.normed A cov B
  let : TopologicalSpace (Jets.space B) := (Jets.group A cov B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
  let : CompactSpace M.X := M.f.compactSpace
  let : FiniteDimensional ℂ (Jets.space B) := Jets.finite_dimensional B
  let : FiniteDimensional ℝ (Jets.space B) := FiniteDimensional.trans ℝ ℂ _
  let C := Jets.model A cov B
  let D := A.pairing (fin.image M.f) C
  let L := {z : ℂ // z.im < 0}
  let q (z : L) := H.bersJet fin z.val z.property
  obtain ⟨n,j,ind,sp⟩ := finite_independent_generators q
  let w (i : Fin n) : ℂ := (j i).val
  have hw (i : Fin n) : (w i).im < 0 := (j i).property
  obtain ⟨ds,onto⟩ := H.evaluation_submersion fin A cov w hw ind
  refine ⟨n,w,hw,ds,onto,?_⟩
  intro η
  have pairing (z : L) : (fderiv ℂ (fun ζ : tensors M.X => H.bers ζ z.val) 0 η).re =
      (6/Real.pi) * D.eval η (q z) := by
    rw [H.bers_pairing_intrinsic fin A cov η z.val z.property]
    change _ = (6/Real.pi) * A.totalTest η (Jets.form (q z))
    rw [show Jets.form (q z) = H.bersQuadratic fin z.val z.property from H.bersJet_form fin _ _]
  have dpair (i : Fin n) : H.evaluationDerivative w η i = D.eval η (q (j i)) := by
    rw [H.evaluationDerivative_pairing fin A cov w hw]
    change _ = A.totalTest η (Jets.form (q (j i)))
    rw [show Jets.form (q (j i)) = H.bersQuadratic fin (w i) (hw i) from H.bersJet_form fin _ _]
  have nz : (6/Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h v hv
    rw [pairing ⟨v,hv⟩]
    have le : Submodule.span ℝ (range (q ∘ j)) ≤ LinearMap.ker (D.eval η).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change D.eval η (q (j i)) = 0
      rw [← dpair i,h]
      rfl
    rw [sp] at le
    have eq := le (Submodule.subset_span (s := range q) (mem_range_self (⟨v,hv⟩ : L)))
    change D.eval η (q ⟨v,hv⟩) = 0 at eq
    rw [eq,mul_zero]
  · intro h
    funext i
    rw [dpair i]
    exact (mul_eq_zero.mp ((pairing (j i)).symm.trans (h (w i) (hw i)))).resolve_left nz


/-- If the descended Bers kernels span the intrinsic real cotangent
space, finite evaluations give a map to its entire continuous dual,
with exactly the Beltrami derivative. This isolates the remaining
spanning problem from the analytic and finite-dimensional arguments. -/
theorem full_dual_coordinate_of_span [CompactSpace S] (fin : P.Finite)
    (A : PreferredPacking M.X) (cov : A.Covers) :
    let B := M.f '' P
    letI : Finite B := fin.image M.f
    letI := Jets.group A cov B
    letI := Jets.normed A cov B
    letI : TopologicalSpace (Jets.space B) := (Jets.group A cov B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
    Submodule.span ℝ (range (fun z : {z : ℂ // z.im < 0} => H.bersJet fin z.val z.property)) = ⊤ →
    ∃ (n : ℕ) (w : Fin n → ℂ) (_hw : ∀ i, (w i).im < 0)
      (F : tensors M.X → (Jets.space B →L[ℝ] ℝ))
      (L : tensors M.X →L[ℝ] (Jets.space B →L[ℝ] ℝ)),
      HasStrictFDerivAt F L 0 ∧ Surjective L ∧
        (∀ η q, L η q = A.totalTest η (Jets.form q)) ∧
        (∀ η ξ, F η = F ξ ↔ H.evaluationMap w η = H.evaluationMap w ξ) := by
  intro B hs
  let : Finite B := fin.image M.f
  let := Jets.group A cov B
  let := Jets.normed A cov B
  let : TopologicalSpace (Jets.space B) := (Jets.group A cov B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
  let : CompactSpace M.X := M.f.compactSpace
  let : FiniteDimensional ℂ (Jets.space B) := Jets.finite_dimensional B
  let : FiniteDimensional ℝ (Jets.space B) := FiniteDimensional.trans ℝ ℂ _
  let C := Jets.model A cov B
  let D := A.pairing (fin.image M.f) C
  let q (z : {z : ℂ // z.im < 0}) := H.bersJet fin z.val z.property
  obtain ⟨n,j,ind,sp⟩ := finite_independent_generators q
  let w (i : Fin n) : ℂ := (j i).val
  have hw (i : Fin n) : (w i).im < 0 := (j i).property
  let b : Module.Basis (Fin n) ℝ (Jets.space B) := Module.Basis.mk ind (by rw [sp,hs])
  have be (i : Fin n) : b i = q (j i) := Module.Basis.mk_apply _ _ _
  let R : (Fin n → ℝ) ≃ₗ[ℝ] (Jets.space B →L[ℝ] ℝ) :=
    (b.constr ℝ).trans LinearMap.toContinuousLinearMap
  let J : (Fin n → ℝ) →L[ℝ] (Jets.space B →L[ℝ] ℝ) := R.toLinearMap.toContinuousLinearMap
  let F := J ∘ H.evaluationMap w
  let L := J.comp (H.evaluationDerivative w)
  have e (η : tensors M.X) : L η = D.eval η := by
    have eq : (L η).toLinearMap = (D.eval η).toLinearMap := by
      apply b.ext
      intro i
      change (b.constr ℝ (H.evaluationDerivative w η)) (b i) = D.eval η (b i)
      rw [b.constr_basis,H.evaluationDerivative_pairing fin A cov w hw,be]
      change _ = A.totalTest η (Jets.form (q (j i)))
      rw [show Jets.form (q (j i)) = H.bersQuadratic fin (w i) (hw i) from H.bersJet_form fin _ _]
    ext v
    exact DFunLike.congr_fun eq v
  refine ⟨n,w,hw,F,L,J.hasStrictFDerivAt.comp 0 (H.evaluationMap_strict w hw),?_,?_,?_⟩
  · intro v
    obtain ⟨η,h⟩ := D.surjective v
    exact ⟨η,(e η).trans h⟩
  · intro η v
    rw [e]
    rfl
  · intro η ξ
    exact R.injective.eq_iff

end HyperbolicMotionData
end Teichmuller.Gardiner
end
