/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersTrace

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate ENNReal NNReal
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor Surface.Beltrami

namespace InverseSheets
variable {ι : Type} [Countable ι] {U D : Set ℂ} (B : InverseSheets ι U D)

/-- Local L¹ contraction of the trace. -/
theorem trace_norm_bound (k : ℂ → ℂ) {E : Set ℂ} (me : MeasurableSet E) (se : E ⊆ U)
    (ik : IntegrableOn k D) :
    (∫ z in E, ‖B.trace k z‖) ≤ ∫ w in B.lifted E, ‖k w‖ := by
  let ν := volume.restrict E
  let F (i : ι) (z : ℂ) : ℂ := (‖B.term k i z‖ : ℝ)
  have ii (i : ι) : Integrable (F i) ν :=
    ((B.term_norm_integral k me se ik i).1.norm).ofReal
  have hs : Summable (fun i => ∫ z, ‖F i z‖ ∂ν) := by
    simpa only [F,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using
      B.summable_term_norm k me se ik
  have ir : Integrable (fun z => ∑' i, ‖B.term k i z‖) ν := by
    have q := (summable_integrable_trace ii hs).2.re
    apply q.congr
    filter_upwards [(B.trace_integrable k me se ik).1] with z hz
    change (∑' i, F i z).re = _
    rw [show (∑' i, F i z) = ((∑' i, ‖B.term k i z‖):ℝ) from
      (Complex.ofReal_tsum _).symm]
    rfl
  have bd : (∫ z in E, ‖B.trace k z‖) ≤ ∫ z in E, ∑' i, ‖B.term k i z‖ := by
    apply integral_mono_ae (B.trace_integrable k me se ik).2.norm ir
    filter_upwards [(B.trace_integrable k me se ik).1] with z hz
    exact norm_tsum_le_tsum_norm hz
  refine bd.trans_eq ?_
  have eq : (∫ z in E, ∑' i, ‖B.term k i z‖) = ∑' i, ∫ z in E, ‖B.term k i z‖ :=
    (integral_tsum_of_summable_integral_norm
      (fun i => (B.term_norm_integral k me se ik i).1.norm)
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using
        B.summable_term_norm k me se ik)).symm
  rw [eq]
  simp_rw [(B.term_norm_integral k me se ik _).2]
  have d : Pairwise (fun i j => Disjoint (B.branch i '' E) (B.branch j '' E)) :=
    fun i j ne => (B.disjoint ne).mono (image_mono se) (image_mono se)
  exact (integral_iUnion (fun i => B.image_measurable me se i) d ((ik.mono_set (B.lifted_subset se)).norm)).symm

end InverseSheets

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

/-- A countable measurable partition subordinate to evenly covered
coordinate neighborhoods, including punctured neighborhoods. -/
theorem coordinate_partition (fin : P.Finite) (e : Coordinate M.X) :
    ∃ (E U : ℕ → Set ℂ) (I : ℕ → Type) ( _cnt : ∀ i, Countable (I i))
      (B : ∀ i, InverseSheets (I i) (U i) Collar.halfPlane),
    (∀ i, U i ⊆ H.regularTarget e ∧ MeasurableSet (E i) ∧ E i ⊆ U i) ∧
    (⋃ i, E i) = H.regularTarget e ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    (∀ i j, EqOn (H.projection ∘ (B i).branch j) e.val.symm (U i)) ∧
    (∀ i z, z ∈ Collar.halfPlane → ∀ y ∈ U i, H.projection z = e.val.symm y → ∃ j, (B i).branch j y = z) := by
  let V := H.regularTarget e
  have loc (x : ℂ) : ∃ (U : Set ℂ) (ι : Type) (_ : Countable ι) (B : InverseSheets ι U Collar.halfPlane),
      (x ∈ V → x ∈ U) ∧ U ⊆ V ∧
      (∀ i, EqOn (H.projection ∘ B.branch i) e.val.symm U) ∧
      (∀ z ∈ Collar.halfPlane, ∀ y ∈ U, H.projection z = e.val.symm y → ∃ i, B.branch i y = z) := by
    by_cases hx : x ∈ V
    · obtain ⟨U,ι,c,B,hxU,sub,eq,onto⟩ := H.coordinate_sheets fin e x hx
      exact ⟨U,ι,c,B,fun _ => hxU,sub,eq,onto⟩
    · let B : InverseSheets PUnit ∅ Collar.halfPlane := ⟨fun _ => id,isOpen_empty,
        fun _ => differentiableOn_id,fun _ => injOn_id _,fun _ _ hz => hz.elim,
        fun _ _ ne => (ne (Subsingleton.elim _ _)).elim⟩
      exact ⟨∅,PUnit,inferInstance,B,fun h => (hx h).elim,empty_subset _,fun _ _ h => h.elim,
        fun _ _ _ h => h.elim⟩
  choose U I cnt B hx sub comm onto using loc
  obtain ⟨n,hn⟩ := (HereditarilyLindelofSpace.isLindelof V).indexed_countable_subcover
    U (fun x => (B x).open_base) (fun z hz => mem_iUnion.mpr ⟨z,hx z hz⟩)
  let A := U ∘ n
  let E := disjointed A
  have s (i : ℕ) : E i ⊆ A i := disjointed_subset A i
  have m (i : ℕ) : MeasurableSet (E i) := by
    rw [show E = disjointed A from rfl,disjointed_apply,Finset.sup_eq_iSup]
    exact (B (n i)).open_base.measurableSet.diff (MeasurableSet.iUnion
      fun j => MeasurableSet.iUnion fun _ => (B (n j)).open_base.measurableSet)
  refine ⟨E,A,I ∘ n,fun i => cnt (n i),fun i => B (n i),fun i => ⟨sub (n i),m i,s i⟩,
    ?_,disjoint_disjointed A,fun i => comm (n i),fun i => onto (n i)⟩
  rw [show E = disjointed A from rfl,iUnion_disjointed]
  exact Subset.antisymm (iUnion_subset fun i => sub (n i)) hn


/-- The trace integrates over arbitrary regular coordinate pieces.
The estimate and pairing are obtained by countable additivity on the
actual covering. -/
theorem trace_chart_integral (fin : P.Finite) (k : ℂ → ℂ) (ik : IntegrableOn k Collar.halfPlane)
    (e : Coordinate M.X) {T : Set ℂ} (mt : MeasurableSet T) (st : T ⊆ H.regularTarget e) :
    let W := Collar.halfPlane ∩ H.projection ⁻¹' (e.val.symm '' T)
    IntegrableOn (H.traceCoeff k e) T ∧
      (∫ z in T, ‖H.traceCoeff k e z‖) ≤ ∫ z in W, ‖k z‖ ∧
      (∀ (η : tensors M.X) (a : Param M.X), H.regularTarget e ⊆ a.U →
        EqOn a.f e.val.symm (H.regularTarget e) →
        (∫ z in T, η.val a z * H.traceCoeff k e z) =
          ∫ z in W, H.parameters.lift η z * k z) := by
  intro W
  obtain ⟨E,U,I,cnt,B,data,cov,dis,comm,onto⟩ := H.coordinate_partition fin e
  let A (i : ℕ) := E i ∩ T
  have sa (i : ℕ) : A i ⊆ U i := inter_subset_left.trans (data i).2.2
  have ma (i : ℕ) : MeasurableSet (A i) := (data i).2.1.inter mt
  have acov : (⋃ i, A i) = T := by
    simp only [A,← iUnion_inter,cov,inter_eq_right.mpr st]
  have ad : Pairwise (fun i j => Disjoint (A i) (A j)) := fun _ _ h => (dis h).mono inter_subset_left inter_subset_left
  let V (i : ℕ) := (B i).lifted (A i)
  have ve (i : ℕ) : V i = Collar.halfPlane ∩ H.projection ⁻¹' (e.val.symm '' A i) :=
    H.coordinate_lifted_eq e (B i) (comm i) (onto i) (sa i)
  have vm (i : ℕ) : MeasurableSet (V i) := by
    let := cnt i
    exact MeasurableSet.iUnion fun j => (B i).image_measurable (ma i) (sa i) j
  have vd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j ne
    rw [ve,ve]
    apply Set.disjoint_left.mpr
    rintro z ⟨_,y,hy,e1⟩ ⟨_,v,hv,e2⟩
    have eq := e.val.symm.injOn ((data i).1 (sa i hy)).1 ((data j).1 (sa j hv)).1 (e1.trans e2.symm)
    exact Set.disjoint_left.mp (ad ne) hy (eq.symm ▸ hv)
  have vcov : (⋃ i, V i) = W := by
    simp_rw [ve]
    rw [← inter_iUnion,← preimage_iUnion,← image_iUnion,acov]
  have iw : IntegrableOn k W := ik.mono_set inter_subset_left
  have summ : Summable fun i => ∫ z in V i, ‖k z‖ := by
    have eq := Measure.restrict_iUnion (μ := volume) vd vm
    unfold IntegrableOn at iw
    rw [← vcov,eq] at iw
    exact iw.summable_integral
  have tlocal (i : ℕ) : EqOn (H.traceCoeff k e) ((B i).trace k) (A i) :=
    (H.traceCoeff_local k e (B i) (data i).1 (comm i) (onto i)).mono (sa i)
  have int (i : ℕ) : IntegrableOn (H.traceCoeff k e) (A i) := by
    let := cnt i
    exact ((B i).trace_integrable k (ma i) (sa i) ik).2.congr_fun (tlocal i).symm (ma i)
  have le (i : ℕ) : (∫ z in A i, ‖H.traceCoeff k e z‖) ≤ ∫ z in V i, ‖k z‖ := by
    let := cnt i
    rw [setIntegral_congr_fun (ma i) (fun z hz => congrArg norm (tlocal i hz))]
    exact (B i).trace_norm_bound k (ma i) (sa i) ik
  have hs := summ.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) le
  have it := integrableOn_iUnion_of_summable_integral_norm int hs
  rw [acov] at it
  refine ⟨it,?_ ,?_⟩
  · rw [← acov,integral_iUnion ma ad (by rw [acov]; exact it.norm),← vcov,integral_iUnion vm vd (by rw [vcov]; exact iw.norm)]
    exact hs.tsum_le_tsum le summ
  · intro η a ha ea
    have intT : IntegrableOn (fun z => η.val a z * H.traceCoeff k e z) T :=
      it.mul_of_top_right ((Lp.memLp (η.val a)).restrict T)
    have intW : IntegrableOn (fun z => H.parameters.lift η z * k z) W :=
      iw.mul_of_top_right ((Lp.memLp (H.parameters.lift η)).restrict W)
    have pair (i : ℕ) : (∫ z in A i, η.val a z * H.traceCoeff k e z) =
        ∫ z in V i, H.parameters.lift η z * k z := by
      let := cnt i
      rw [setIntegral_congr_fun (ma i) (fun z hz => congrArg (fun v => η.val a z * v) (tlocal i hz))]
      exact H.parameters.inverse_sheets_pairing (B i) a ((data i).1.trans ha)
        (fun j z hz => (comm i j hz).trans (ea ((data i).1 hz)).symm)
        k ik η (ma i) (sa i)
    rw [← acov,integral_iUnion ma ad (by rwa [acov]),← vcov,integral_iUnion vm vd (by rwa [vcov])]
    exact tsum_congr pair

theorem traceCoeff_integrable (fin : P.Finite) (k : ℂ → ℂ) (ik : IntegrableOn k Collar.halfPlane)
    (e : Coordinate M.X) : IntegrableOn (H.traceCoeff k e) e.val.target := by
  have m := (H.regularTarget_open fin e).measurableSet
  have hi := (H.trace_chart_integral fin k ik e m (Subset.rfl)).1
  have eq : (H.traceCoeff k e) = (H.regularTarget e).indicator (H.traceCoeff k e) := by
    ext z
    by_cases h : z ∈ H.regularTarget e
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,H.traceCoeff_zero k e z h]
  have h : Integrable (H.traceCoeff k e) volume := eq ▸ (integrable_indicator_iff m).mpr hi
  exact h.integrableOn

end HyperbolicMotionData
end Teichmuller.Gardiner
end
