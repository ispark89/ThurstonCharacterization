/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Distortion

@[expose] public section
open Surface Surface.FiniteType
/-! # A criterion for sharp extremality from embedded cylinders

Raw annuli give a lower bound for every representative. To show that
a particular distortion is optimal it suffices to find height ratios
exceeding each smaller candidate. No extremal metric theorem is used.
-/
open Surface Thurston Set
open scoped Manifold
noncomputable section
namespace Teichmuller.Extremal

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P C : Set S}

/-- Heights may be tested on one fixed representative of a marked class. -/
theorem same_test {N M : MarkedRiemannSurface S P}
    (eq : TeichmullerSpace.mk N = TeichmullerSpace.mk M)
    {h : ℝ} (test : RepresentsCylinder N C true h) : RepresentsCylinder M C true h := by
  let := M.topology
  let := M.charted
  let := N.topology
  let := N.charted
  obtain ⟨a,da,_,iso⟩ := TeichmullerSpace.mk_eq_mk.mp eq
  obtain ⟨pos,u,hol,av,per,inj,core,emb⟩ := test
  let b := (N.f.trans a).trans M.f.symm
  have rel : SurfaceIsotopicRel b.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
    have v := iso.postcomp M.f.symm
    rwa [show M.f.symm.toContinuousMap.comp M.f.toContinuousMap =
      (Homeomorph.refl S).toContinuousMap from by ext; exact M.f.symm_apply_apply _] at v
  have fix : b '' P = P := rel.image_marking (by simp)
  refine ⟨pos,a ∘ u,da.comp_mdifferentiableOn hol,?_,fun z hz => congrArg a (per z hz),
    fun x y e => inj x y (a.injective e),?_,fun t z hz w hw e => emb t z hz w hw (a.injective e)⟩
  · rintro z hz ⟨p,hp,e⟩
    have eq' : M.f.symm (a (u z)) = p := M.f.symm_apply_eq.mpr e.symm
    have hit : b (N.f.symm (u z)) ∈ P := by simp [b,eq',hp]
    have hh := b.injective.mem_set_image.mp (fix.symm.subset hit)
    exact av z hz ⟨_,hh,N.f.apply_symm_apply _⟩
  · have r := CurveIsotopic.change_marking rel (Q := P) (by simp)
      (range fun t : ℝ => N.f.symm (u t))
    rw [show ⇑(Homeomorph.refl S) = @id S from rfl, Set.image_id] at r
    refine core.trans (r.symm.trans ?_)
    rw [← range_comp]
    simpa [b,Function.comp_def] using
      (CurveIsotopic.refl P (range fun t : ℝ => b (N.f.symm (u t))))

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

/-- The raw annulus comparison allows any bound strictly above K.
No maximizer, positivity or boundedness of height spectra is presumed. -/
def HeightTransfer (M N : MarkedRiemannSurface S P) : Prop :=
  ∀ {K : ℝ} (g : M.X ≃ₜ N.X), RingQC K g →
    SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P →
    ∀ {K' : ℝ}, K < K' → ∀ {C : Set S}, Essential P C →
    ∀ {h : ℝ}, RepresentsCylinder M C true h →
      ∃ l : ℝ, RepresentsCylinder N C true l ∧ h ≤ K' * l

/-- A sequence of curve classes detecting a proposed bound, expressed
without limits and without postulating any heightDistance identity. -/
def HeightWitness (M N : MarkedRiemannSurface S P) (L : ℝ) : Prop :=
  ∀ k : ℝ, 1 ≤ k → k < L → ∃ C : Set S, Essential P C ∧
    0 < cylinderHeight (TeichmullerSpace.mk N) C true ∧
    k * cylinderHeight (TeichmullerSpace.mk N) C true <
      cylinderHeight (TeichmullerSpace.mk M) C true

variable {M N : MarkedRiemannSurface S P} {K L : ℝ}

private def tests (x y : TeichmullerSpace S P) : Set ℝ :=
  insert 0 {r : ℝ | ∃ C, Essential P C ∧
    r = Real.log (cylinderHeight x C true / cylinderHeight y C true) / 2}

private theorem log_bound (tr : HeightTransfer M N)
    (g : M.X ≃ₜ N.X) (qc : RingQC K g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P) :
    Real.log K / 2 ∈ upperBounds (tests (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) := by
  have kn := Real.log_nonneg qc.1
  have kp := zero_lt_one.trans_le qc.1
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
  refine le_of_forall_gt_imp_ge_of_dense fun J gt => (div_le_iff₀ b).mpr ?_
  apply Real.sSup_le _ (mul_nonneg (kp.trans gt).le b.le)
  rintro h ⟨A,eq,test⟩
  obtain ⟨l,t,le⟩ := tr g qc iso gt hC (same_test eq test)
  refine le.trans (mul_le_mul_of_nonneg_left ?_ (kp.trans gt).le)
  refine le_csSup ?_ ⟨N,rfl,t⟩
  exact of_not_not fun unb => b.ne (Real.sSup_of_not_bddAbove unb).symm

/-- Each marked K-ring-QC map controls the cylinder-supremum heightDistance. -/
theorem HeightTransfer.lower (tr : HeightTransfer M N) (K : ℝ) :
    LowerBound M N (Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))) K := by
  intro g qc iso
  have le : heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N) ≤ Real.log K / 2 :=
    csSup_le (s := tests _ _) ⟨0,Or.inl rfl⟩ (log_bound tr g qc iso)
  exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le qc.1)).mp (by linarith)

/-- The sharp cylinder witnesses force the proposed distortion to equal
the exponential of twice the height-ratio heightDistance. -/
theorem HeightTransfer.sharp (tr : HeightTransfer M N) (f : RepresentsQC M N L)
    (w : HeightWitness M N L) :
    Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) = L := by
  obtain ⟨g,qc,_,iso⟩ := f
  apply le_antisymm (tr.lower L g qc iso)
  let x := TeichmullerSpace.mk M
  let y := TeichmullerSpace.mk N
  have bdd : BddAbove (tests x y) := ⟨_,log_bound tr g qc iso⟩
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

/-- Kerckhoff extremality follows from transfer, two explicit representatives,
rigidity at unit distortion, and sharp approximating classes. -/
theorem extremal_of_tests (tr : HeightTransfer M N)
    (f : RepresentsQC M N L) (r : RepresentsQC N M L)
    (rigid : L = 1 → TeichEquivalent M N) (w : HeightWitness M N L) :
    HeightExtremalPair M N := by
  unfold HeightExtremalPair
  dsimp only
  refine ⟨tr.lower,?_⟩
  rw [tr.sharp f w]
  exact ⟨f,r,rigid⟩

end Teichmuller.Extremal
end
