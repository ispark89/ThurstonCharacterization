/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.NormalizedVariation

@[expose] public section
/-! # Integration of trivial directions from the analytic ray theorems

The normalized solution moves marked points by o(t) when the
cotangent pairing vanishes. A continuously varying finite tent
deformation restores the points and the marking. Its source
coefficient differs from tη by o(t) in L∞, not just pointwise. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology Asymptotics
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Beltrami Surface.SphereQuadratic

variable {P : Set Y}

def rayPositions (hp : P.Finite) (η : Coeff) (t : ℝ) : ↥(nodes hp) → ℂ :=
  fun i => rayAffine η t i.val

def rayCorrection (hp : P.Finite) (η : Coeff) (t : ℝ) : ↥(nodes hp) → ℂ :=
  fun i => i.val - rayPositions hp η t i

theorem rayCorrection_zero (hp : P.Finite) (η : Coeff) : rayCorrection hp η 0 = 0 := by
  funext i
  simp [rayCorrection,rayPositions,rayAffine_zero]

theorem rayCorrection_size_small (hp : P.Finite) (η : Coeff)
    (h : ∀ w ∈ nodes hp, HasDerivAt (fun t : ℝ => rayAffine η t w) (0:ℂ) 0)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, Tent.size (rayCorrection hp η t) ≤ ε * |t| := by
  classical
  let c := ε / ((Fintype.card ↥(nodes hp) : ℝ)+1)
  have cp : 0 < c := by dsimp [c]; positivity
  have each (i : ↥(nodes hp)) : ∀ᶠ t : ℝ in 𝓝 0,
      ‖rayCorrection hp η t i‖ ≤ c * |t| := by
    have e := (h i.val i.property).isLittleO.bound cp
    filter_upwards [e] with t ht
    simpa [rayCorrection,rayPositions,rayAffine_zero,norm_sub_rev] using ht
  filter_upwards [eventually_all.mpr each] with t b
  unfold Tent.size
  refine (Finset.sum_le_sum fun i _ => b i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcc : (Fintype.card ↥(nodes hp) : ℝ) * c ≤ ε := by
    dsimp [c]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcc (abs_nonneg _)

/-- A separation radius valid for all sufficiently short ray times. -/
theorem rayPositions_radius (hp : P.Finite) (η : Coeff)
    (h : ∀ w ∈ nodes hp, HasDerivAt (fun t : ℝ => rayAffine η t w) (0:ℂ) 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i j : ↥(nodes hp), i ≠ j → R ≤ dist (rayPositions hp η t i) (rayPositions hp η t j) := by
  obtain ⟨R,hr,sep⟩ := Tent.radius (p := fun i : ↥(nodes hp) => i.val) Subtype.val_injective
  refine ⟨R/2,half_pos hr,eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  by_cases neq : i = j
  · exact Eventually.of_forall fun _ ne => (ne neq).elim
  have cont : ContinuousAt
      (fun t : ℝ => dist (rayPositions hp η t i) (rayPositions hp η t j)) 0 :=
    (h i.val i.property).continuousAt.dist (h j.val j.property).continuousAt
  have e : R/2 < dist (rayPositions hp η 0 i) (rayPositions hp η 0 j) := by
    simp only [rayPositions,rayAffine_zero]
    exact (half_lt_self hr).trans_le (sep i j neq)
  filter_upwards [cont.eventually (lt_mem_nhds e)] with t ht _
  exact ht.le

/-- The actual path of corrected maps, with all marks fixed. -/
def correctedRay (hp : P.Finite) (η : Coeff) (R t : ℝ) : Y ≃ₜ Y :=
  (rayMap η t).trans (Tent.maps (rayPositions hp η t) R (rayCorrection hp η t))

theorem correctedRay_zero (hp : P.Finite) (η : Coeff) (R : ℝ) :
    correctedRay hp η R 0 = Homeomorph.refl Y := by
  rw [correctedRay,rayMap_zero,rayCorrection_zero,Tent.zero]
  rfl

theorem correctedRay_fixes (hp : P.Finite) (η : Coeff) {R t : ℝ}
    (sep : ∀ i j : ↥(nodes hp), i ≠ j → R ≤ dist (rayPositions hp η t i) (rayPositions hp η t j))
    (sm : Tent.size (rayCorrection hp η t) < R) :
    ∀ x ∈ P, correctedRay hp η R t x = x := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    change Tent.maps _ _ _ (rayMap η t ∞) = ∞
    rw [show rayMap η t ∞ = ∞ from (normalized (rayCoeff η t)).2.2,Tent.infinity]
  | coe w =>
    let i : ↥(nodes hp) := ⟨w,(mem_nodes hp w).mpr hx⟩
    change Tent.maps _ _ _ (rayMap η t w) = (w:Y)
    rw [rayMap_finite η t w]
    change Tent.maps (rayPositions hp η t) R (rayCorrection hp η t)
      (rayPositions hp η t i : Y) = (w:Y)
    rw [Tent.place sep sm i]
    simp [rayCorrection,i]

/-- Joint continuity of a corrected path, proved for arbitrary
homeomorphism paths before specialization to the normalized ray. -/
private theorem corrected_path_continuous {ι : Type} [Fintype ι]
    (a : I → Y ≃ₜ Y) (w : ι → ℂ)
    (joint : Continuous (fun z : I × Y => a z.1 z.2))
    (finite : ∀ s i, a s (w i : Y) ∈ south.source)
    {R : ℝ}
    (small : ∀ s, Tent.size (fun i => w i - south (a s (w i : Y))) < R) :
    Continuous (fun z : I × Y =>
      Tent.maps (fun i => south (a z.1 (w i : Y))) R
        (fun i => w i - south (a z.1 (w i : Y))) (a z.1 z.2)) := by
  let pos (s : I) (i : ι) := south (a s (w i : Y))
  have cp : Continuous pos := by
    apply continuous_pi
    intro i
    let j : I → I × Y := fun s => (s, (w i : Y))
    have cj : Continuous j := continuous_id.prodMk continuous_const
    have c : Continuous (fun s : I => a s (w i : Y)) := joint.comp cj
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (south.continuousAt (finite s i)).comp (f := fun u : I => a u (w i : Y)) c.continuousAt
  have cd : Continuous (fun s : I => w - pos s) := continuous_const.sub cp
  let p : C(I, ι → ℂ) := ⟨pos,cp⟩
  let d : C(I, ι → ℂ) := ⟨_,cd⟩
  have moves := Tent.moving p d small
  let j : I × Y → I × Y := fun z => (z.1, a z.1 z.2)
  have cj : Continuous j := continuous_fst.prodMk joint
  exact moves.comp cj

set_option maxHeartbeats 1000000 in
theorem correctedRay_joint (hp : P.Finite) (η : Coeff) {R t : ℝ}
    (joint : Continuous (fun z : I × Y => rayMap η ((z.1:ℝ)*t) z.2))
    (small : ∀ s : I, Tent.size (rayCorrection hp η ((s:ℝ)*t)) < R) :
    Continuous (fun z : I × Y => correctedRay hp η R ((z.1:ℝ)*t) z.2) := by
  let a : I → Y ≃ₜ Y := fun s => rayMap η ((s:ℝ)*t)
  exact corrected_path_continuous a (fun i : ↥(nodes hp) => i.val) joint
    (fun s i => finite_image (normalized (rayCoeff η ((s:ℝ)*t))).2.2 i.val) small

set_option maxHeartbeats 1000000 in
theorem correctedRay_isotopic (hp : P.Finite) (η : Coeff) {R t : ℝ}
    (joint : Continuous (fun z : I × Y => rayMap η ((z.1:ℝ)*t) z.2))
    (small : ∀ s : I, Tent.size (rayCorrection hp η ((s:ℝ)*t)) < R)
    (sep : ∀ s : I, ∀ i j : ↥(nodes hp), i ≠ j →
      R ≤ dist (rayPositions hp η ((s:ℝ)*t) i) (rayPositions hp η ((s:ℝ)*t) j)) :
    SurfaceIsotopicRel (correctedRay hp η R t).toContinuousMap
      (Homeomorph.refl Y).toContinuousMap P := by
  let a (s : I) := correctedRay hp η R ((s:ℝ)*t)
  let b (_ : I) := Homeomorph.refl Y
  have start : a 0 = b 0 := by simp [a,b,correctedRay_zero]
  have agree : ∀ s, ∀ x ∈ P, a s x = b s x :=
    fun s x hx => correctedRay_fixes hp η (sep s) (small s) x hx
  have ca : Continuous (fun z : I × Y => a z.1 z.2) := correctedRay_joint hp η joint small
  have cb : Continuous (fun z : I × Y => b z.1 z.2) := continuous_snd
  have iso := Tent.relative_path (P := P) (a := a) (b := b) start ca cb agree
  simpa [a,b] using iso

set_option maxHeartbeats 1000000 in
/-- Once the analytic first-variation and joint-continuity theorems
are supplied, integration in the punctured-sphere marking is proved.
The correction estimate is independent of Teichmüller existence. -/
theorem sphere_trivialDirections_of_ray {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (variation : ∀ η : Coeff, RayFirstVariation η)
    (joint : ∀ η : Coeff, RayJointContinuous η) :
    SphereTrivialDirections P := by
  intro η ann ε δ ep dp
  have deriv : ∀ w ∈ nodes hp, HasDerivAt (fun t : ℝ => rayAffine η t w) (0:ℂ) 0 :=
    fun _ hw => ray_zero_at_marks hp hi h0 h1 η ann (variation η) hw
  obtain ⟨R,hr,sep⟩ := rayPositions_radius hp η deriv
  have size := rayCorrection_size_small hp η deriv (ε := R*ε/8) (by positivity)
  obtain ⟨r,rp,j⟩ := joint η
  have normSmall : ∀ᶠ t : ℝ in 𝓝 0,
      |t| * ‖η‖ < 1 ∧ (R*ε/8) * |t| < R ∧
      R⁻¹*((R*ε/8) * |t|) < 1/8 ∧
      |t| * ‖η‖ + 8*(R⁻¹*((R*ε/8) * |t|)) < 1 := by
    have a : Continuous (fun t : ℝ => |t| * ‖η‖) := continuous_abs.mul continuous_const
    have b : Continuous (fun t : ℝ => (R*ε/8) * |t|) := continuous_const.mul continuous_abs
    have c : Continuous (fun t : ℝ => R⁻¹*((R*ε/8) * |t|)) := continuous_const.mul b
    have d : Continuous (fun t : ℝ => |t| * ‖η‖ + 8*(R⁻¹*((R*ε/8) * |t|))) := a.add (continuous_const.mul c)
    exact (a.continuousAt.eventually (gt_mem_nhds (by norm_num))).and
      ((b.continuousAt.eventually (gt_mem_nhds (by simpa using hr))).and
        ((c.continuousAt.eventually (gt_mem_nhds (by norm_num))).and
          (d.continuousAt.eventually (gt_mem_nhds (by norm_num)))))
  obtain ⟨s,sp,near⟩ := Metric.eventually_nhds_iff_ball.mp (size.and (sep.and normSmall))
  let t := min (min δ r) (s/2)
  have tp : 0 < t := lt_min (lt_min dp rp) (half_pos sp)
  have td : t ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have tr : t ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have ts : t < s := (min_le_right _ _).trans_lt (half_lt_self sp)
  have inball (u : I) : (u:ℝ)*t ∈ Metric.ball (0:ℝ) s := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg u.property.1,abs_of_pos tp]
    exact (mul_le_of_le_one_left tp.le u.property.2).trans_lt ts
  have atT := near t (by simpa [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos tp] using ts)
  have allSmall (u : I) : Tent.size (rayCorrection hp η ((u:ℝ)*t)) < R :=
    (near _ (inball u)).1.trans_lt (near _ (inball u)).2.2.2.1
  have allSep (u : I) := (near _ (inball u)).2.1
  have iso := correctedRay_isotopic hp η (j t tp.le tr) allSmall allSep
  have fixP := correctedRay_fixes hp η atT.2.1 (atT.1.trans_lt atT.2.2.2.1)
  have fix : Normalized (correctedRay hp η R t) :=
    ⟨fixP _ ((mem_nodes hp _).mp h0),fixP _ ((mem_nodes hp _).mp h1),fixP _ hi⟩
  have v := rayCoeff_val atT.2.2.1
  have n : ‖(rayCoeff η t).val‖ = |t| * ‖η‖ := by
    rw [v,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have mulBound := mul_le_mul_of_nonneg_left atT.1 (inv_nonneg.mpr hr.le)
  obtain ⟨ω,close,eq⟩ := tent_correct_coefficient (rayCoeff η t) (rayPositions hp η t) hr
    (rayCorrection hp η t) (atT.1.trans_lt atT.2.2.2.1)
    (mulBound.trans_lt atT.2.2.2.2.1) (by rw [n]; linarith [atT.2.2.2.2.2]) fix
  refine ⟨t,ω,tp,td,?_,?_⟩
  · rw [eq]
    exact iso
  · rw [← v]
    refine close.trans ((mul_le_mul_of_nonneg_left mulBound (by norm_num : 0 ≤ (8:ℝ))).trans_eq ?_)
    rw [abs_of_pos tp]
    field_simp

/-- The remaining analytic hypotheses, stated together at the exact
interface needed by the sphere extremality argument. -/
theorem sphere_trivialDirections_of_cauchy {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (representation : ∀ η : Coeff, RayCauchyRepresentation η)
    (weightedConvergence : ∀ η : Coeff, RayWeightedDerivativeConvergence η)
    (joint : ∀ η : Coeff, RayJointContinuous η) :
    SphereTrivialDirections P :=
  sphere_trivialDirections_of_ray hp hi h0 h1
    (fun η => ray_firstVariation_of_representation η (representation η) (weightedConvergence η)) joint

end Teichmuller.Gardiner
end
