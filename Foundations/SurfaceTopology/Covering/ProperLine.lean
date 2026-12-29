/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.SurfaceLiftedCurves
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
open HyperbolicSurface.Representatives Surface.Separation Surface.Curves
/-! # Proper planar lines and Jordan–Schönflies

An embedded closed line in the plane is proper, so its one-point
compactification is a Jordan curve. Rounding that circle, with the
point at infinity retained, gives a planar straightening.
-/
open Set Function Topology Filter Surface Thurston Metric
open scoped OnePoint
noncomputable section
namespace Surface.Covering

/-- One-point compactification of a proper embedded line in the plane
is a Jordan circle. -/
theorem proper_line_jordan {u : ℝ → ℂ} (hu : IsClosedEmbedding u) :
    Nonempty (range (OnePoint.map u) ≃ₜ Circle) := by
  have cont : Continuous (OnePoint.map u) := OnePoint.continuous_map hu.continuous (by
    rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact]
    exact hu.tendsto_cocompact)
  have inj : Injective (OnePoint.map u) := by
    intro x y h
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · rfl
    · exact (OnePoint.coe_ne_infty _ h.symm).elim
    · exact (OnePoint.coe_ne_infty _ h).elim
    · exact congrArg OnePoint.some (hu.injective (OnePoint.coe_injective h))
  let e := (cont.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let a := onePointEquivSphereOfFinrankEq (ι := Fin 2) (V := ℝ) (by simp)
  let b := Complex.orthonormalBasisOneI.repr.symm
  have eq : b '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = sphere (0:ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [mem_sphere,dist_zero_right] at hw
      rw [mem_sphere,dist_zero_right,b.norm_map,hw]
    · intro hz
      refine ⟨b.symm z,?_,b.apply_symm_apply z⟩
      rw [mem_sphere,dist_zero_right,b.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp hz
  let h := (b.toHomeomorph.image (sphere (0:EuclideanSpace ℝ (Fin 2)) 1)).trans (Homeomorph.setCongr eq)
  exact ⟨e.symm.trans (a.trans h)⟩

/-- Every homeomorphism of the compactified plane fixing infinity
restricts to a plane homeomorphism. -/
theorem restrict_infinity (h : OnePoint ℂ ≃ₜ OnePoint ℂ) (fix : h ∞ = ∞) :
    ∃ g : ℂ ≃ₜ ℂ, ∀ z, (g z : OnePoint ℂ) = h z := by
  let A := range (OnePoint.some : ℂ → OnePoint ℂ)
  have eq : h '' A = A := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z,⟨w,rfl⟩,rfl⟩
      exact OnePoint.ne_infty_iff_exists.mp (fun e => OnePoint.coe_ne_infty w (h.injective (e.trans fix.symm)))
    · rintro _ ⟨w,rfl⟩
      refine ⟨h.symm w,?_,h.apply_symm_apply _⟩
      exact OnePoint.ne_infty_iff_exists.mp (fun e => OnePoint.coe_ne_infty w
        ((h.apply_symm_apply (w:OnePoint ℂ)).symm.trans ((congrArg h e).trans fix)))
  let c : ℂ ≃ₜ A := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  let g := c.trans ((h.image A).trans ((Homeomorph.setCongr eq).trans c.symm))
  exact ⟨g,fun z => congrArg Subtype.val (c.apply_symm_apply
    ((Homeomorph.setCongr eq) ((h.image A) (c z))))⟩

/-- Proper topological lines admit global straightening coordinates
on the plane, without a smooth or conformal structure. -/
theorem proper_line_straightening {u : ℝ → ℂ} (hu : IsClosedEmbedding u) :
    ∃ g : ℂ ≃ₜ ℂ, g '' range u = range (Complex.ofReal : ℝ → ℂ) := by
  let l : ℝ → ℂ := Complex.ofReal
  have hl : IsClosedEmbedding l := Complex.isUniformEmbedding_ofReal.isClosedEmbedding
  obtain ⟨a,ac⟩ := round_sphere_circle (proper_line_jordan hu)
  obtain ⟨b,bc⟩ := round_sphere_circle (proper_line_jordan hl)
  have ainf : a ∞ ∈ OnePoint.some '' sphere (0:ℂ) 1 := ac ▸
    mem_image_of_mem a (show (∞ : OnePoint ℂ) ∈ range (OnePoint.map u) from ⟨∞,rfl⟩)
  have binf : b ∞ ∈ OnePoint.some '' sphere (0:ℂ) 1 := bc ▸
    mem_image_of_mem b (show (∞ : OnePoint ℂ) ∈ range (OnePoint.map l) from ⟨∞,rfl⟩)
  obtain ⟨x,hx,xe⟩ := ainf
  obtain ⟨y,hy,ye⟩ := binf
  have nx := mem_sphere_zero_iff_norm.mp hx
  have ny := mem_sphere_zero_iff_norm.mp hy
  have xn : x ≠ 0 := by intro h; simp [h] at nx
  have yn : y ≠ 0 := by intro h; simp [h] at ny
  let r := y/x
  have rn : r ≠ 0 := div_ne_zero yn xn
  have nr : ‖r‖ = 1 := by rw [norm_div,ny,nx,div_one]
  let m := Homeomorph.mulLeft₀ r rn
  let M := m.onePointCongr
  have preserve : M '' (OnePoint.some '' sphere (0:ℂ) 1) =
      OnePoint.some '' sphere (0:ℂ) 1 := by
    have eq : m '' sphere (0:ℂ) 1 = sphere (0:ℂ) 1 := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw ⊢
        change ‖r*w‖ = 1
        rw [norm_mul,nr,hw,mul_one]
      · intro hz
        refine ⟨m.symm z,?_,m.apply_symm_apply z⟩
        have e : r * m.symm z = z := m.apply_symm_apply z
        have n := congrArg norm e
        rw [norm_mul,nr,one_mul,mem_sphere_zero_iff_norm.mp hz] at n
        exact mem_sphere_zero_iff_norm.mpr n
    rw [image_image]
    change (OnePoint.some ∘ m) '' sphere (0:ℂ) 1 = _
    rw [image_comp,eq]
  let H := a.trans (M.trans b.symm)
  have fix : H ∞ = ∞ := by
    change b.symm (M (a ∞)) = ∞
    rw [← xe]
    apply b.injective
    rw [b.apply_symm_apply,← ye]
    change ((r*x : ℂ) : OnePoint ℂ) = (y : OnePoint ℂ)
    exact congrArg OnePoint.some (div_mul_cancel₀ _ xn)
  have round : H '' range (OnePoint.map u) = range (OnePoint.map l) := by
    change (b.symm ∘ M ∘ a) '' range (OnePoint.map u) = _
    rw [image_comp,image_comp,ac,preserve,← bc,b.image_symm,b.injective.preimage_image]
  obtain ⟨g,hg⟩ := restrict_infinity H fix
  have memb (v : ℝ → ℂ) (z : ℂ) :
      (z:OnePoint ℂ) ∈ range (OnePoint.map v) ↔ z ∈ range v := by
    constructor
    · rintro ⟨t,e⟩
      induction t using OnePoint.rec
      · exact (OnePoint.coe_ne_infty _ e.symm).elim
      · exact ⟨_,OnePoint.coe_injective e⟩
    · rintro ⟨t,rfl⟩; exact ⟨(t:OnePoint ℝ),rfl⟩
  refine ⟨g,?_⟩
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply (memb l _).mp
    rw [hg,← round]
    exact mem_image_of_mem H ((memb u _).mpr hw)
  · intro hz
    refine ⟨g.symm z,?_,g.apply_symm_apply z⟩
    apply (memb u _).mp
    have zz := (hg (g.symm z)).symm.trans (congrArg OnePoint.some (g.apply_symm_apply z))
    have mem : H (g.symm z : ℂ) ∈ H '' range (OnePoint.map u) :=
      round.symm ▸ (zz.symm ▸ (memb l z).mpr hz)
    exact H.injective.mem_set_image.mp mem

/-- A continuous signed coordinate for a proper line. The negative and
positive sets are both nonempty connected open half-planes in the
straightening coordinates, and the zero set is exactly the line. -/
theorem proper_line_signed_coordinate {u : ℝ → ℂ} (hu : IsClosedEmbedding u) :
    ∃ F : ℂ → ℝ, Continuous F ∧ IsOpenMap F ∧
      (∀ z, z ∈ range u ↔ F z = 0) ∧
      IsConnected {z | F z < 0} ∧ IsConnected {z | 0 < F z} := by
  obtain ⟨g,hg⟩ := proper_line_straightening hu
  let F := Complex.im ∘ g
  have ch : Continuous F := Complex.continuous_im.comp g.continuous
  have zero (z : ℂ) : z ∈ range u ↔ F z = 0 := by
    rw [← g.injective.mem_set_image,hg]
    constructor
    · rintro ⟨r,hr⟩
      change (g z).im = 0
      rw [← hr,Complex.ofReal_im]
    · intro h
      refine ⟨(g z).re,?_⟩
      apply Complex.ext
      · simp
      · simpa [F] using h.symm
  have cn (K : Set ℂ) (hk : IsConnected K) : IsConnected (g ⁻¹' K) := by
    rw [← g.image_symm]
    exact hk.image g.symm g.symm.continuous.continuousOn
  refine ⟨F,ch,Complex.isOpenMap_im.comp g.isOpenMap,zero,cn {z | z.im < 0} ?_,cn {z | 0 < z.im} ?_⟩
  · exact ⟨⟨-Complex.I,by simp⟩,
      (convex_halfSpace_im_lt 0).isPreconnected⟩
  · exact ⟨⟨Complex.I,by simp⟩,
      (convex_halfSpace_im_gt 0).isPreconnected⟩


end Surface.Covering
end
