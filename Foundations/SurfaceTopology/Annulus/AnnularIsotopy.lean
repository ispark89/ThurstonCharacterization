/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Isotopy.IsotopyExtension

@[expose] public section
open Surface.Isotopy Surface.Curves
/-! # Sliding cores in a collared annulus

This proves the ambient-isotopy step once a common embedded annulus
with the two curves as interior level circles has been constructed.
It does not assume or assert that all freely homotopic embedded
circles already admit such an annulus.
-/
open Set Function Surface Thurston Topology
open scoped unitInterval
noncomputable section
namespace Surface.Annulus

theorem intervalPush_den (c : ℝ) (hc : 0 < c) (x : I) :
    0 < 1-(x:ℝ)+c*(x:ℝ) := by
  by_cases h : (x:ℝ) = 0
  · simp [h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr x.property.2)
      (mul_pos hc (lt_of_le_of_ne x.property.1 (Ne.symm h)))

/-- A fractional linear increasing self-map of the interval. -/
def intervalPush (c : ℝ) (hc : 0 < c) (x : I) : I :=
  ⟨c*(x:ℝ)/(1-(x:ℝ)+c*(x:ℝ)),div_nonneg (mul_nonneg hc.le x.property.1) (intervalPush_den c hc x).le,
    (div_le_one (intervalPush_den c hc x)).mpr (by linarith [x.property.2])⟩

theorem intervalPush_cont (c : I → ℝ) (cc : Continuous c) (hc : ∀ t, 0 < c t) :
    Continuous (fun z : I × I => intervalPush (c z.1) (hc z.1) z.2) := by
  apply Continuous.subtype_mk
  let x : I × I → ℝ := fun z => (z.2:ℝ)
  have cx : Continuous x := continuous_subtypeVal.comp continuous_snd
  exact ((cc.comp continuous_fst).mul cx).div
    ((continuous_const.sub cx).add ((cc.comp continuous_fst).mul cx))
    (fun z => (intervalPush_den (c z.1) (hc z.1) z.2).ne')

private theorem push_cancel (c : ℝ) (hc : 0 < c) (x : I) :
    intervalPush c⁻¹ (inv_pos.mpr hc) (intervalPush c hc x) = x := by
  apply Subtype.ext
  have d := (intervalPush_den c hc x).ne'
  have d' := (intervalPush_den c⁻¹ (inv_pos.mpr hc) (intervalPush c hc x)).ne'
  change c⁻¹*(c*(x:ℝ)/(1-(x:ℝ)+c*(x:ℝ)))/
    (1-c*(x:ℝ)/(1-(x:ℝ)+c*(x:ℝ))+c⁻¹*(c*(x:ℝ)/(1-(x:ℝ)+c*(x:ℝ)))) = (x:ℝ)
  change 1-c*(x:ℝ)/(1-(x:ℝ)+c*(x:ℝ))+c⁻¹*(c*(x:ℝ)/(1-(x:ℝ)+c*(x:ℝ))) ≠ 0 at d'
  rw [div_eq_iff d']
  field_simp [hc.ne',d]
  ring

theorem intervalPush_homeomorph (c : ℝ) (hc : 0 < c) :
    IsHomeomorph (intervalPush c hc) := by
  let iv := intervalPush c⁻¹ (inv_pos.mpr hc)
  have left : LeftInverse iv (intervalPush c hc) := push_cancel c hc
  have right : RightInverse iv (intervalPush c hc) := by
    intro x
    simpa only [inv_inv] using push_cancel c⁻¹ (inv_pos.mpr hc) x
  let e : I ≃ I := ⟨_,iv,left,right⟩
  have cont : Continuous e := (intervalPush_cont (fun _ => c) continuous_const (fun _ => hc)).comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : I => ((0:I),x)))
  exact cont.homeoOfEquivCompactToT2.isHomeomorph

/-- Move any interior level of the interval to any other by a jointly
continuous family of endpoint-fixing homeomorphisms. -/
theorem interval_slide (a b : I) (ha : 0 < (a:ℝ)) (ha' : (a:ℝ) < 1)
    (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) < 1) :
    ∃ H : ContinuousMap (I × I) I, (∀ x, H (0,x) = x) ∧
      (∀ t, H (t,0) = 0 ∧ H (t,1) = 1) ∧ H (1,a) = b ∧
      ∀ t : I, IsHomeomorph (fun x => H (t,x)) := by
  let d := (b:ℝ)*(1-(a:ℝ))/((a:ℝ)*(1-(b:ℝ)))
  have dpos : 0 < d := div_pos (mul_pos hb (sub_pos.mpr ha'))
    (mul_pos ha (sub_pos.mpr hb'))
  let c (t : I) : ℝ := 1-(t:ℝ)+(t:ℝ)*d
  have cpos (t : I) : 0 < c t := by
    rw [show c t = 1-(t:ℝ)+d*(t:ℝ) by unfold c; ring]
    exact intervalPush_den d dpos t
  have cc : Continuous c := (continuous_const.sub continuous_subtypeVal).add
    (continuous_subtypeVal.mul continuous_const)
  let H : ContinuousMap (I × I) I := ⟨fun z => intervalPush (c z.1) (cpos z.1) z.2,
    intervalPush_cont c cc cpos⟩
  refine ⟨H,?_,?_,?_,fun t => intervalPush_homeomorph (c t) (cpos t)⟩
  · intro x
    apply Subtype.ext
    change c 0*(x:ℝ)/(1-(x:ℝ)+c 0*(x:ℝ)) = (x:ℝ)
    have c0 : c 0 = 1 := by simp [c]
    rw [c0]
    ring_nf
  · intro t
    constructor <;> apply Subtype.ext
    · change c t*0/(1-0+c t*0) = 0
      simp
    · change c t*1/(1-1+c t*1) = 1
      simp [div_self (cpos t).ne']
  · apply Subtype.ext
    change c 1*(a:ℝ)/(1-(a:ℝ)+c 1*(a:ℝ)) = (b:ℝ)
    have c1 : c 1 = d := by simp [c]
    rw [c1,div_eq_iff (intervalPush_den d dpos a).ne']
    unfold d
    field_simp [ha.ne',sub_ne_zero.mpr hb'.ne.symm]
    ring

variable {S : Type} [TopologicalSpace S] [T2Space S]
  {P A : Set S}

/-- The ambient image of a level circle in an embedded closed annulus. -/
def annulusLevel (e : Circle × I ≃ₜ A) (t : I) : Set S :=
  range (fun z : Circle => (e (z,t)).val)

/-- Two interior level circles in a closed annulus avoiding the marked
set are ambient isotopic rel the marks, provided its frontier lies in
the two boundary levels. This is the annulus-slide step, not an
annulus-existence or homotopy-to-isotopy theorem. -/
theorem annulus_level_isotopic_general (e : Circle × I ≃ₜ A) (dis : Disjoint A P)
    (front : ∀ x : A, x.val ∈ frontier A → (e.symm x).2 = 0 ∨ (e.symm x).2 = 1)
    (a b : I) (ha : 0 < (a:ℝ)) (ha' : (a:ℝ) < 1)
    (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) < 1) :
    CurveIsotopic P (annulusLevel e a) (annulusLevel e b) := by
  obtain ⟨H,h0,fix,h1,hh⟩ := interval_slide a b ha ha' hb hb'
  let K (z : I × A) : A := e ((e.symm z.2).1,H (z.1,(e.symm z.2).2))
  have cj : Continuous (fun z : I × A => e.symm z.2) := e.symm.continuous.comp continuous_snd
  have ck : Continuous K :=
    e.continuous.comp ((continuous_fst.comp cj).prodMk
      (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp cj))))
  have start (x : A) : K (0,x) = x := by
    simp only [K,h0]
    exact e.apply_symm_apply x
  have home (t : I) : IsHomeomorph (fun x : A => K (t,x)) :=
    (e.symm.trans (((Homeomorph.refl Circle).prodCongr ((hh t).homeomorph _)).trans e)).isHomeomorph
  have edge (t : I) (x : A) (hx : x.val ∈ frontier A) : K (t,x) = x := by
    unfold K
    rcases front x hx with h|h
    · rw [h,(fix t).1,← h]
      exact e.apply_symm_apply x
    · rw [h,(fix t).2,← h]
      exact e.apply_symm_apply x
  have cl : IsClosed A := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  obtain ⟨u,iso,onA,_⟩ := extend_supported_isotopy cl dis ⟨K,ck⟩ start home edge
  have map_level (z : Circle) : u (e (z,a)).val = (e (z,b)).val := by
    rw [onA (e (z,a))]
    change (e ((e.symm (e (z,a))).1,H (1,(e.symm (e (z,a))).2))).val = _
    rw [e.symm_apply_apply,h1]
  refine ⟨u,iso,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z,(map_level z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨z,rfl⟩,map_level z⟩

set_option linter.unusedSectionVars false in
theorem annulus_level_isotopic [CompactSpace S] (e : Circle × I ≃ₜ A) (dis : Disjoint A P)
    (front : ∀ x : A, x.val ∈ frontier A → (e.symm x).2 = 0 ∨ (e.symm x).2 = 1)
    (a b : I) (ha : 0 < (a:ℝ)) (ha' : (a:ℝ) < 1)
    (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) < 1) :
    CurveIsotopic P (annulusLevel e a) (annulusLevel e b) :=
  annulus_level_isotopic_general e dis front a b ha ha' hb hb'

end Surface.Annulus
end
