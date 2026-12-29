/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.ForwardBounds
public import Foundations.TeichmullerSpaces.Extremal.Attainment

@[expose] public section
open HyperbolicSurface.Representatives Surface Surface.FiniteType
/-! # Sharp height tests are stable under approximation of both endpoints

Neither the metric axioms nor any part of the extremal theorem is used.
The two endpoints may vary independently. No single curve needs to
realize the limiting height ratio. -/
open Surface Thurston Set Filter Topology
noncomputable section
namespace Teichmuller.Extremal
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}
  {M N M' N' : MarkedRiemannSurface S P} {K L t : ℝ} {C : Set S}

local notation "H(" U "," V ")" => cylinderHeight (TeichmullerSpace.mk U) V true

theorem embedded_bounded [HasStraightening S] (fin : P.Finite) (neg : Negative S P)
    (M : MarkedRiemannSurface S P) (hc : Essential P C) :
    BddAbove {h | ∃ R : MarkedRiemannSurface S P, TeichmullerSpace.mk R =
      TeichmullerSpace.mk M ∧ RepresentsCylinder R C true h} := by
  obtain ⟨A,ha⟩ := External.finite_uniformization fin neg M
  obtain ⟨g,hg,iso⟩ := A.straightens C hc
  obtain ⟨r,_,_,_,top⟩ := A.maximal fin ha hc.2.1 hc.1.some.symm g hg iso
  refine ⟨r,?_⟩
  rintro h ⟨R,e,pos,u,du,av,per,i,core,_⟩
  exact top.2 ⟨R,e,pos,u,du,av,per,i,core,by simp⟩

theorem _root_.Surface.FiniteType.RepresentsQC.height_le [HasStraightening S] (f : RepresentsQC M N K)
    (fin : P.Finite) (neg : Negative S P) (hc : Essential P C) :
    H(M,C) ≤ K * H(N,C) := by
  have hn : 0 ≤ H(N,C) := Real.sSup_nonneg (by rintro _ ⟨_,_,r⟩; exact r.1.le)
  have kp := zero_lt_one.trans_le f.one_le
  obtain ⟨g,q,_,i⟩ := f
  apply Real.sSup_le _ (mul_nonneg kp.le hn)
  rintro h ⟨R,eq,r⟩
  have bd : ∀ᶠ J in 𝓝[>] K, h ≤ J * H(N,C) := by
    filter_upwards [self_mem_nhdsWithin] with J hJ
    obtain ⟨l,s,a⟩ := height_transfer_negative fin neg M N g q i (show K < J from hJ)
      hc (same_test eq r)
    exact a.trans (mul_le_mul_of_nonneg_left (le_csSup (embedded_bounded fin neg N hc)
      ⟨N,rfl,s⟩) (kp.trans hJ).le)
  exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (continuousAt_id.mul_const H(N,C)).tendsto) bd

/-- A matched pair carries a forward map whose bound is detected by
one essential cylinder. -/
def Matched (M N : MarkedRiemannSurface S P) : Prop :=
  ∃ L, RepresentsQC M N L ∧ ∃ C, Essential P C ∧ 0 < H(N,C) ∧ H(M,C) = L * H(N,C)

/-- Independent perturbations of both markings by arbitrarily small QC maps. -/
def Approximable (M N : MarkedRiemannSurface S P) : Prop :=
  ∀ t : ℝ, 1 < t → ∃ M' N', RepresentsQC M M' t ∧ RepresentsQC N N' t ∧ Matched M' N'

omit [CompactSpace S] in
theorem Matched.witness (m : Matched M N) :
    ∃ L, RepresentsQC M N L ∧ HeightWitness M N L := by
  obtain ⟨J,f,C,hc,h,e⟩ := m
  exact ⟨J,f,fun k _ l => ⟨C,hc,h,(mul_lt_mul_of_pos_right l h).trans_eq e.symm⟩⟩

omit [CompactSpace S] in
theorem Approximable.exists_qc (app : Approximable M N) :
    ∃ K, RepresentsQC M N K := by
  obtain ⟨A,B,f,g,h⟩ := app 2 (by norm_num)
  obtain ⟨_,q,_⟩ := h
  exact ⟨_,(f.trans q).trans g.symm⟩

/-- A factor t is lost at each end when estimating optimal distortion
and when comparing heights. Choose t so that the four factors together
are smaller than the strict gap in the proposed test. -/
theorem Approximable.witness [HasStraightening S] (app : Approximable M N)
    (fin : P.Finite) (neg : Negative S P) : HeightWitness M N (qcInf M N) := by
  intro k kp gap
  have k0 := zero_lt_one.trans_le kp
  have ct : ContinuousAt (fun t : ℝ => t^4 * k) 1 := by fun_prop
  have close := ct.eventually (gt_mem_nhds (show (1:ℝ)^4 * k < qcInf M N by simpa using gap))
  obtain ⟨t,ht,small⟩ := ((eventually_mem_nhdsWithin (s := Ioi (1:ℝ)) (a := 1)).and
    (close.filter_mono nhdsWithin_le_nhds)).exists
  have tp := zero_lt_one.trans (show 1 < t from ht)
  obtain ⟨A,B,f,g,J,q,C,hc,b,e⟩ := app t ht
  have min := ((f.trans q).trans g.symm).inf_le
  have d : t^2*k < J := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    calc
      _ = t^4*k := by ring
      _ < qcInf M N := small
      _ ≤ t*J*t := min
      _ = _ := by ring
  have e1 := f.symm.height_le fin neg hc
  have e2 := g.height_le fin neg hc
  have n : 0 < H(N,C) :=
    pos_of_mul_pos_right (b.trans_le (g.symm.height_le fin neg hc)) tp.le
  refine ⟨C,hc,n,lt_of_mul_lt_mul_left ?_ tp.le⟩
  calc
    t * (k * H(N,C)) ≤ t * (k * (t * H(B,C))) := by gcongr
    _ = t^2*k * H(B,C) := by ring
    _ < J * H(B,C) := mul_lt_mul_of_pos_right d b
    _ = H(A,C) := e.symm
    _ ≤ t * H(M,C) := e1

theorem Approximable.extremal [HasStraightening S] (app : Approximable M N)
    (fin : P.Finite) (neg : Negative S P)
    (cp : ∀ K, IsCompact (Representatives M N K)) : HeightExtremalPair M N := by
  obtain ⟨_,e⟩ := app.exists_qc
  obtain ⟨L,f,m⟩ := attainment_of_compact e fun K _ => cp K
  have eq : qcInf M N = L := le_antisymm f.inf_le (le_csInf ⟨L,f⟩ fun _ h => m _ h)
  exact extremal_negative_of_forward fin neg f (eq ▸ app.witness fin neg)


private def heightTests (x y : TeichmullerSpace S P) : Set ℝ :=
  insert 0 {r : ℝ | ∃ C, Essential P C ∧
    r = Real.log (cylinderHeight x C true / cylinderHeight y C true) / 2}


/-- Sharpness at the infimum does not require a minimizing map. -/
theorem HeightWitness.infimum [HasStraightening S] (w : HeightWitness M N (qcInf M N)) (f : RepresentsQC M N K)
    (fin : P.Finite) (neg : Negative S P) :
    Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) = qcInf M N := by
  apply le_antisymm
  · refine le_csInf ⟨K,f⟩ ?_
    rintro J ⟨g,q,_,i⟩
    exact HeightTransfer.lower (height_transfer_negative fin neg M N) J g q i
  let x := TeichmullerSpace.mk M
  let y := TeichmullerSpace.mk N
  have bdd : BddAbove (heightTests x y) := by
    refine ⟨Real.log K / 2,?_⟩
    have kn := Real.log_nonneg f.one_le
    rintro _ (rfl|⟨C,hC,rfl⟩)
    · exact div_nonneg kn (by norm_num)
    let H (A : MarkedRiemannSurface S P) := cylinderHeight (TeichmullerSpace.mk A) C true
    have pos (A : MarkedRiemannSurface S P) : 0 ≤ H A :=
      Real.sSup_nonneg (by rintro _ ⟨_,_,r⟩; exact r.1.le)
    change Real.log (H M / H N) / 2 ≤ Real.log K / 2
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rcases (pos N).eq_or_lt with b|b
    · rw [← b,div_zero,Real.log_zero]; exact kn
    rcases (pos M).eq_or_lt with a|a
    · rw [← a,zero_div,Real.log_zero]; exact kn
    apply Real.log_le_log (div_pos a b)
    exact (div_le_iff₀ b).mpr (f.height_le fin neg hC)
  have pos : 0 ≤ heightDistance x y := le_csSup bdd (Or.inl rfl)
  let d := 2 * heightDistance x y
  have one : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr (by unfold d; linarith)
  by_contra! lt
  obtain ⟨A,ha,hp,gt⟩ := w (Real.exp d) one lt
  have est : Real.log (cylinderHeight x A true / cylinderHeight y A true) / 2 ≤ heightDistance x y :=
    le_csSup bdd (Or.inr ⟨A,ha,rfl⟩)
  have strict := Real.log_lt_log (Real.exp_pos d) ((lt_div_iff₀ hp).mpr gt)
  rw [Real.log_exp] at strict
  unfold d x y at strict
  unfold x y at est
  linarith


theorem Approximable.infimum [HasStraightening S] (app : Approximable M N)
    (fin : P.Finite) (neg : Negative S P) :
    Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) = qcInf M N :=
  (app.witness fin neg).infimum app.exists_qc.choose_spec fin neg
end Teichmuller.Extremal
end
