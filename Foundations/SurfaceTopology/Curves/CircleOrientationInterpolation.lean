/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.CircleLiftInterpolation
public import Foundations.SurfaceTopology.Epstein.EpsteinChangeParam

@[expose] public section
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Disk
open Surface.Curves Surface.Epstein

def circleTurn (t : ℝ) : Circle := Circle.exp (2*Real.pi*t)

theorem circleTurn_continuous : Continuous circleTurn :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

theorem circleTurn_surjective : Surjective circleTurn := by
  intro z
  obtain ⟨t,ht⟩ := Circle.exp_surjective z
  exact ⟨t/(2*Real.pi),by rwa [circleTurn,mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

theorem circleTurn_simple : Simple circleTurn := by
  refine ⟨circleTurn_continuous,?_,?_⟩
  · intro t
    exact Circle.exp_eq_exp.mpr ⟨1,by push_cast; ring⟩
  · intro s t h
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h
    exact ⟨k,mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩

/-- The two orientations of an angular parametrization cannot be joined
by a closed-loop homotopy. Lift the homotopy on its parameter square
and compare its two vertical sides, using uniqueness of lifts. -/
theorem circleTurn_not_reverse : ¬ Move ∅ circleTurn (fun t => circleTurn (-t)) := by
  rintro ⟨H,_,loop,start,last⟩
  let a : C(I,ℝ) := ⟨fun t => 2*Real.pi*t.val,continuous_const.mul continuous_subtypeVal⟩
  have base (t : I) : H (0,t) = Circle.exp (a t) := start t
  let F := Circle.isCoveringMap_exp.liftHomotopy H a base
  have proj (z : I × I) : Circle.exp (F z) = H z :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H a base) z
  have zero (t : I) : F (0,t) = a t := Circle.isCoveringMap_exp.liftHomotopy_zero H a base t
  have eq : (fun r : I => F (r,1)) = fun r : I => F (r,0) + 2*Real.pi := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      ((F.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const) _ 0
    · change F (0,1) = F (0,0)+2*Real.pi
      rw [zero,zero]
      change 2*Real.pi*1 = 2*Real.pi*0 + 2*Real.pi
      ring
    · funext r
      change Circle.exp (F (r,1)) = Circle.exp (F (r,0)+2*Real.pi)
      rw [Circle.periodic_exp,proj,proj,loop]
  have initial : Circle.exp (F (1,0)) = 1 := by
    rw [proj,last]
    simp [circleTurn]
  have rev : (fun t : I => F (1,t)) = fun t : I => F (1,0) - 2*Real.pi*t.val := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_const.sub (continuous_const.mul continuous_subtypeVal)) _ 0
    · simp
    · funext t
      change Circle.exp (F (1,t)) = Circle.exp (F (1,0)-2*Real.pi*t.val)
      rw [proj,last,Circle.exp_sub,initial,one_div,← Circle.exp_neg]
      unfold circleTurn
      ring
  have p := congrFun eq (1:I)
  have n := congrFun rev (1:I)
  change F (1,1) = F (1,0)+2*Real.pi at p
  change F (1,1) = F (1,0)-2*Real.pi*1 at n
  linarith [Real.pi_pos]

/-- A circle homeomorphism continuously homotopic to the identity
has an isotopy through circle homeomorphisms: the existing increasing
lift interpolation descends to the circle. -/
theorem circle_isotopy_of_id_homotopy (H : C(I × Circle,Circle))
    (h0 : ∀ z, H (0,z) = z) (h1 : Bijective (fun z => H (1,z))) :
    ∃ F : C(I × Circle,Circle), (∀ t, Bijective (fun z => F (t,z))) ∧
      (∀ z, F (0,z) = z) ∧ ∀ z, F (1,z) = H (1,z) := by
  let g (t : ℝ) := H (1,circleTurn t)
  have hg : Simple g := ⟨H.continuous.comp (continuous_const.prodMk circleTurn_continuous),
    fun t => congrArg (fun z => H (1,z)) (circleTurn_simple.period t),
    fun s t e => circleTurn_simple.inj s t (h1.1 e)⟩
  have rg : range circleTurn = range g := by
    rw [circleTurn_surjective.range_eq]
    exact ((h1.2.comp circleTurn_surjective).range_eq).symm
  have mv : Move ∅ circleTurn g := by
    refine ⟨⟨fun z => H (z.1,circleTurn z.2),H.continuous.comp
      (continuous_fst.prodMk (circleTurn_continuous.comp
        (continuous_subtypeVal.comp continuous_snd)))⟩,
      fun _ => notMem_empty _,?_,fun t => h0 _,fun _ => rfl⟩
    intro t
    exact congrArg (fun z => H (t,z)) circleTurn_simple.period.eq.symm
  obtain ⟨u,inc,cu,step,he⟩ := change_param circleTurn_simple hg rg mv circleTurn_not_reverse
  obtain ⟨K,bij,k0,k1⟩ := interpolate_lift circleTurn_simple inc cu step
  let j : Circle ≃ₜ range circleTurn :=
    (Homeomorph.Set.univ Circle).symm.trans (Homeomorph.setCongr circleTurn_surjective.range_eq.symm)
  let F : C(I × Circle,Circle) :=
    ⟨fun z => (K (z.1,j z.2)).val,continuous_subtypeVal.comp
      (K.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))⟩
  refine ⟨F,fun t => ?_,fun z => ?_,fun z => ?_⟩
  · exact j.symm.bijective.comp ((bij t).comp j.bijective)
  · exact congrArg Subtype.val (k0 (j z))
  · obtain ⟨t,rfl⟩ := circleTurn_surjective z
    have eq := congrArg Subtype.val (k1 t)
    exact eq.trans (he t).symm

/-- Homotopic circle homeomorphisms are joined by an actual isotopy,
not just a homotopy. No orientation sign is chosen on either chart. -/
theorem circle_isotopy_of_homotopy (H : C(I × Circle,Circle))
    (b0 : Bijective (fun z => H (0,z))) (b1 : Bijective (fun z => H (1,z))) :
    ∃ F : C(I × Circle,Circle), (∀ t, Bijective (fun z => F (t,z))) ∧
      (∀ z, F (0,z) = H (0,z)) ∧ ∀ z, F (1,z) = H (1,z) := by
  let e := (show Continuous (Equiv.ofBijective (fun z => H (0,z)) b0) from
    H.continuous.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
  let L : C(I × Circle,Circle) := ⟨fun z => H (z.1,e.symm z.2),H.continuous.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))⟩
  have l0 (z : Circle) : L (0,z) = z := e.apply_symm_apply z
  obtain ⟨K,bij,k0,k1⟩ := circle_isotopy_of_id_homotopy L l0 (b1.comp e.symm.bijective)
  let F : C(I × Circle,Circle) := ⟨fun z => K (z.1,e z.2),K.continuous.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩
  refine ⟨F,fun t => (bij t).comp e.bijective,fun z => k0 (e z),fun z => ?_⟩
  exact (k1 (e z)).trans (congrArg (fun x => H (1,x)) (e.symm_apply_apply z))

end Surface.Disk
end
