/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

namespace ReturnBox
variable (R : ReturnBox q J)

/-- Shift each copy of the fundamental interval to the original row. -/
def bandShift (y : ℝ) (n : ℤ) (z : ℂ) := z + (xy 0 y - n * (R.T : ℂ))

def band (y : ℝ) (z : ℂ) := R.f (R.bandShift y ⌊z.re / R.T⌋ z)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem bandShift_re (y : ℝ) (n : ℤ) (z : ℂ) :
    (R.bandShift y n z).re = z.re - n * R.T := by simp [bandShift,xy,sub_eq_add_neg]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem bandShift_im (y : ℝ) (n : ℤ) (z : ℂ) :
    (R.bandShift y n z).im = z.im + y := by simp [bandShift,xy]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem bandShift_mem (y : ℝ) (n : ℤ) (z : ℂ) :
    (R.bandShift y n z).re ∈ Ico 0 R.T ↔ ⌊z.re / R.T⌋ = n := by
  rw [R.bandShift_re,Int.floor_eq_iff,le_div_iff₀ R.length,div_lt_iff₀ R.length]
  simp only [mem_Ico]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem band_eval {y : ℝ} {n : ℤ} {z : ℂ} (h : (R.bandShift y n z).re ∈ Ico 0 R.T) :
    R.band y z = R.f (R.bandShift y n z) := by rw [band,(R.bandShift_mem y n z).mp h]

theorem band_germ (cyl : R.cylinder = true) {y : ℝ} {z : ℂ} (hy : z.im + y ∈ R.base) :
    ∃ n : ℤ, R.bandShift y n z ∈ R.D ∧
      R.band y =ᶠ[𝓝 z] R.f ∘ R.bandShift y n := by
  let n := ⌊z.re / R.T⌋
  let τ := R.bandShift y n
  have ct : Continuous τ := by unfold τ bandShift; fun_prop
  have h : (τ z).re ∈ Ico 0 R.T := (R.bandShift_mem y n z).mpr rfl
  have e : xy (τ z).re (z.im+y) = τ z := by
    rw [← R.bandShift_im y n z]
    exact re_add_im _
  refine ⟨n,by change τ z ∈ R.D; rw [← e]; exact R.domain _ hy _ ⟨h.1,h.2.le⟩,?_⟩
  have lt := (continuous_re.comp ct).continuousAt (x := z) (gt_mem_nhds h.2)
  rcases h.1.eq_or_lt with pos|pos
  · have shift := horizontal_translation R.nat R.op R.length (R.domain _ hy) (R.seam cyl _ hy)
    rw [pos,e] at shift
    have low : -R.T < (τ z).re := by rw [← pos]; exact neg_lt_zero.mpr R.length
    filter_upwards [lt,(continuous_re.comp ct).continuousAt (x := z) (lt_mem_nhds low),
      ct.continuousAt.eventually shift] with w hw hh hs
    change (τ w).re < R.T at hw
    change -R.T < (τ w).re at hh
    change R.band y w = R.f (τ w)
    rcases le_or_gt 0 (τ w).re with hp|hp
    · exact R.band_eval ⟨hp,hw⟩
    have nex : R.bandShift y (n-1) w = τ w + R.T := by
      simp [τ,bandShift]; ring
    have ok : (R.bandShift y (n-1) w).re ∈ Ico 0 R.T := by
      rw [nex,add_re,ofReal_re]; constructor <;> linarith
    rw [R.band_eval ok,nex,hs,Function.comp_apply,← e,← pos]
    congr 1
    simp [xy]; ring
  · filter_upwards [lt,(continuous_re.comp ct).continuousAt (x := z) (lt_mem_nhds pos)] with w hw hh
    exact R.band_eval ⟨le_of_lt hh,hw⟩

theorem band_natural (cyl : R.cylinder = true) {y : ℝ} {S : Set ℂ}
    (hy : ∀ z ∈ S, z.im + y ∈ R.base) : NaturalDevelopment q S (R.band y) := by
  have aux (z : ℂ) (hz : z ∈ S) : ∃ (F : ℂ → X) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      NaturalDevelopment q U F ∧ R.band y =ᶠ[𝓝 z] F := by
    obtain ⟨n,mem,eq⟩ := R.band_germ cyl (hy z hz)
    have ct : Continuous (R.bandShift y n) := by unfold bandShift; fun_prop
    refine ⟨_,_,R.op.preimage ct,mem,?_,eq⟩
    rw [show R.bandShift y n = fun w : ℂ => (1:ℂ) * (w - -(xy 0 y - n * (R.T:ℂ))) by
      funext w; simp [bandShift,sub_eq_add_neg]]
    exact R.nat.affine_precomp R.op (by simp)
  constructor
  · intro z hz
    obtain ⟨F,U,op,mem,nd,eq⟩ := aux z hz
    exact ((nd.hol.mdifferentiableAt (op.mem_nhds mem)).congr_of_eventuallyEq eq).mdifferentiableWithinAt
  · intro z hz
    obtain ⟨F,U,op,mem,nd,eq⟩ := aux z hz
    rw [eq.eq_of_nhds]
    exact nd.avoids z mem
  · intro z hz e he
    obtain ⟨F,U,op,mem,nd,eq⟩ := aux z hz
    have d : (e.val ∘ R.band y) =ᶠ[𝓝 z] (e.val ∘ F) := eq.mono (fun w hw => congrArg e.val hw)
    rw [eq.eq_of_nhds,d.deriv_eq]
    exact nd.unit z mem e (eq.eq_of_nhds ▸ he)

end ReturnBox

theorem local_band {Y : Set X} (yo : IsOpen Y) (sat : HorizontalSaturated q Y)
    (per : PeriodicRegion q Y) {p : X} (py : p ∈ Y) :
    ∃ (δ : ℝ) (f : ℂ → X), 0 < δ ∧ NaturalDevelopment q (Complex.im ⁻¹' Ioo (-δ) δ) f ∧
      f 0 = p ∧ MapsTo f (Complex.im ⁻¹' Ioo (-δ) δ) Y := by
  obtain ⟨_,_,all⟩ := per
  obtain ⟨_,_,_,J,R,cyl,_,_,y,hy,eq⟩ := all p py
  have ct : Continuous (xy 0) := by unfold xy; fun_prop
  have mem := R.domain y hy 0 ⟨le_rfl,R.length.le⟩
  have sy : ∀ᶠ s in 𝓝 y, s ∈ R.base ∧ R.f (xy 0 s) ∈ Y := by
    have b : IsOpen R.base := by rw [R.interval]; exact isOpen_Ioo
    have c := R.nat.hol.continuousOn.continuousAt (R.op.mem_nhds mem)
    exact (show ∀ᶠ s in 𝓝 y, s ∈ R.base from b.mem_nhds hy).and
      (ct.continuousAt (x := y) (c (yo.mem_nhds (eq.symm ▸ py))))
  obtain ⟨δ,dp,s⟩ := Metric.eventually_nhds_iff.mp sy
  have good (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-δ) δ) := s (y := z.im+y) (by
    rw [Real.dist_eq,add_sub_cancel_right,abs_lt]; exact hz)
  refine ⟨δ,R.band y,dp,R.band_natural cyl (fun z hz => (good z hz).1),?_,?_⟩
  · simpa [ReturnBox.band,ReturnBox.bandShift] using eq
  intro z hz
  obtain ⟨zy,zs⟩ := good z hz
  let n := ⌊z.re / R.T⌋
  let w := R.bandShift y n z
  have h : w.re ∈ Ico 0 R.T := (R.bandShift_mem y n z).mpr rfl
  have e : xy w.re (z.im+y) = w := by
    rw [← R.bandShift_im y n z]
    exact re_add_im _
  change R.f w ∈ Y
  rw [← e]
  exact sat_run sat R.op R.nat h.1
    (fun t ht => R.domain _ zy t ⟨ht.1,ht.2.trans h.2.le⟩) zs

end Teichmuller.Hubbard
