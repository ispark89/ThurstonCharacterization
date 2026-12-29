/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SideIntersection

@[expose] public section
open HyperbolicSurface.Representatives Surface.Separation Surface.Curves
/-! # Relative parametrization of a Jordan domain by the unit square

The square is the cone over its four edges. In a chart for the chosen
side of a Jordan curve, coning the prescribed boundary values to the
origin identifies precisely the same fibers as the square cone.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Disk
open Pants

def squareBoundary : Set (I × I) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

theorem closed_squareBoundary : IsClosed squareBoundary :=
  (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const)))

namespace SquareDisk

private def mid : I := ⟨1/2,by constructor <;> norm_num⟩
private def axis (t : I) := 2 * t.val - 1
private def rad (z : I × I) := max |axis z.1| |axis z.2|
private def cone (w : I × squareBoundary) : I × I :=
  (Set.Icc.convexComb mid w.2.val.1 w.1, Set.Icc.convexComb mid w.2.val.2 w.1)

private theorem axis_bound (t : I) : |axis t| ≤ 1 := by
  rw [axis,abs_le]
  constructor <;> linarith [t.property.1,t.property.2]

private theorem axis_inj : Injective axis := by
  intro a b h
  unfold axis at h
  exact Subtype.ext (by linarith)

private theorem rad_one {z : I × I} : rad z = 1 ↔ z ∈ squareBoundary := by
  have eq (t : I) : |axis t| = 1 ↔ t = 0 ∨ t = 1 := by
    constructor
    · intro e
      rcases le_total (axis t) 0 with h|h
      · rw [abs_of_nonpos h,axis] at e
        exact Or.inl (Subtype.ext (show t.val = 0 by linarith))
      · rw [abs_of_nonneg h,axis] at e
        exact Or.inr (Subtype.ext (show t.val = 1 by linarith))
    · rintro (rfl|rfl) <;> norm_num [axis]
  change max |axis z.1| |axis z.2| = 1 ↔ _
  constructor
  · intro h
    rcases le_total |axis z.1| |axis z.2| with a|a
    · rw [max_eq_right a] at h
      exact Or.inr (Or.inr ((eq _).mp h))
    · rw [max_eq_left a] at h
      exact ((eq _).mp h).imp_right Or.inl
  · intro h
    apply le_antisymm (max_le (axis_bound _) (axis_bound _))
    rcases h with h|h|h
    · exact le_max_of_le_left ((eq _).mpr (Or.inl h)).ge
    · exact le_max_of_le_left ((eq _).mpr (Or.inr h)).ge
    · exact le_max_of_le_right ((eq _).mpr h).ge

private theorem axis_cone (s t : I) :
    axis (Set.Icc.convexComb mid s t) = t.val * axis s := by
  rw [axis,Set.Icc.coe_convexComb,axis]
  unfold mid
  dsimp
  ring

private theorem scale (z w : I × I) (t : I)
    (l : axis z.1 = t.val * axis w.1) (r : axis z.2 = t.val * axis w.2) :
    rad z = t.val * rad w := by
  rw [rad,l,r,abs_mul,abs_mul,abs_of_nonneg t.property.1,
    ← mul_max_of_nonneg _ _ t.property.1]
  rfl

private theorem radius (w : I × squareBoundary) : rad (cone w) = w.1.val := by
  rw [scale (cone w) w.2.val w.1 (axis_cone _ _) (axis_cone _ _),
    rad_one.mpr w.2.property,mul_one]

private theorem cover : Surjective cone := by
  intro z
  have lo : 0 ≤ rad z := (abs_nonneg _).trans (le_max_left _ _)
  have hi : rad z ≤ 1 := max_le (axis_bound _) (axis_bound _)
  let t : I := ⟨rad z,lo,hi⟩
  have point (x : I) (hx : |axis x| ≤ rad z) : ∃ y : I, axis x = t.val * axis y := by
    rcases lo.eq_or_lt with a|a
    · have h : axis x = 0 := abs_nonpos_iff.mp (hx.trans a.ge)
      exact ⟨0,by change axis x = rad z * _; rw [h,← a,zero_mul]⟩
    · have bd : |axis x / rad z| ≤ 1 := by
        rw [abs_div,abs_of_pos a,div_le_iff₀ a,one_mul]
        exact hx
      let y : I := ⟨(1 + axis x / rad z)/2,by
        rw [abs_le] at bd
        constructor <;> linarith⟩
      have hy : axis y = axis x / rad z := by
        change 2 * ((1 + axis x / rad z)/2) - 1 = _
        ring
      exact ⟨y,by rw [hy]; exact (mul_div_cancel₀ _ a.ne').symm⟩
  obtain ⟨x,hx⟩ := point z.1 (le_max_left _ _)
  obtain ⟨y,hy⟩ := point z.2 (le_max_right _ _)
  rcases lo.eq_or_lt with h|h
  · have ht : t.val = 0 := h.symm
    refine ⟨(t,⟨(0,0),Or.inl rfl⟩),Prod.ext (axis_inj ?_) (axis_inj ?_)⟩
    · change axis (Set.Icc.convexComb mid 0 t) = axis z.1
      rw [axis_cone,hx,ht,zero_mul,zero_mul]
    · change axis (Set.Icc.convexComb mid 0 t) = axis z.2
      rw [axis_cone,hy,ht,zero_mul,zero_mul]
  have bd : (x,y) ∈ squareBoundary := by
    apply rad_one.mp
    apply mul_left_cancel₀ h.ne'
    exact (scale z (x,y) t hx hy).symm.trans (mul_one _).symm
  exact ⟨(t,⟨(x,y),bd⟩),Prod.ext (axis_inj ((axis_cone _ _).trans hx.symm))
    (axis_inj ((axis_cone _ _).trans hy.symm))⟩

private theorem quot : IsQuotientMap cone := by
  let : CompactSpace squareBoundary := isCompact_iff_compactSpace.mp closed_squareBoundary.isCompact
  have c : Continuous cone := by
    unfold cone
    exact (Set.Icc.continuous_convexComb_prod.comp (continuous_const.prodMk
      ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk continuous_fst))).prodMk
      (Set.Icc.continuous_convexComb_prod.comp (continuous_const.prodMk
        ((continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)).prodMk continuous_fst)))
  exact c.isClosedMap.isQuotientMap c cover

private theorem fill {h : squareBoundary → ℂ} (ch : Continuous h) (ih : Injective h)
    (img : range h = Metric.sphere (0:ℂ) 1) :
    ∃ H : I × I → ℂ, Continuous H ∧ Injective H ∧ range H = Metric.closedBall (0:ℂ) 1 ∧
      ∀ z : squareBoundary, H z = h z := by
  let g (w : I × squareBoundary) := w.1.val • h w.2
  have cg : Continuous g := (continuous_subtypeVal.comp continuous_fst).smul (ch.comp continuous_snd)
  have ng (w : I × squareBoundary) : ‖g w‖ = w.1.val := by
    have n : ‖h w.2‖ = 1 := mem_sphere_zero_iff_norm.mp (img ▸ mem_range_self _)
    unfold g
    rw [norm_smul,Real.norm_of_nonneg w.1.property.1,n,mul_one]
  have same (w v : I × squareBoundary) : cone w = cone v ↔ g w = g v := by
    obtain ⟨a,x⟩ := w
    obtain ⟨b,y⟩ := v
    have match' : a = b → (cone (a,x) = cone (b,y) ↔ g (a,x) = g (b,y)) := by
      rintro rfl
      by_cases zero : a.val = 0
      · have h0 : a = 0 := Subtype.ext zero
        simp [h0,cone,g]
      constructor
      · intro e
        have left := congrArg (fun z : I × I => axis z.1) e
        have right := congrArg (fun z : I × I => axis z.2) e
        simp only [cone,axis_cone] at left right
        have xy : x = y := Subtype.ext (Prod.ext (axis_inj (mul_left_cancel₀ zero left))
          (axis_inj (mul_left_cancel₀ zero right)))
        rw [xy]
      · intro e
        have k := congrArg (fun z : ℂ => a.val⁻¹ • z) e
        simp only [g,inv_smul_smul₀ zero] at k
        rw [ih k]
    constructor
    · intro e
      have ab : a = b := Subtype.ext (((radius _).symm.trans (congrArg rad e)).trans (radius _))
      exact (match' ab).mp e
    · intro e
      have ab : a = b := Subtype.ext (((ng _).symm.trans (congrArg norm e)).trans (ng _))
      exact (match' ab).mpr e
  obtain ⟨s,hs⟩ := cover.hasRightInverse
  let H := g ∘ s
  have comp (w) : H (cone w) = g w := (same _ _).mp (hs _)
  have ch' : Continuous H := quot.continuous_iff.mpr ((show H ∘ cone = g from funext comp).symm ▸ cg)
  have ih' : Injective H := by
    intro a b eq
    exact (hs a).symm.trans (((same _ _).mpr eq).trans (hs b))
  refine ⟨H,ch',ih',?_,?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (ng (s z)).le.trans (s z).1.property.2
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    by_cases nz : z = 0
    · let w : I × squareBoundary := (0,⟨(0,0),Or.inl rfl⟩)
      exact ⟨cone w,by rw [comp]; simp [w,g,nz]⟩
    have pos := norm_pos_iff.mpr nz
    have onCircle : ‖z‖⁻¹ • z ∈ range h := by
      rw [img,mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
        inv_mul_cancel₀ pos.ne']
    obtain ⟨x,hx⟩ := onCircle
    let w : I × squareBoundary := (⟨‖z‖,pos.le,hz⟩,x)
    refine ⟨cone w,?_⟩
    rw [comp]
    change ‖z‖ • h x = z
    rw [hx,smul_inv_smul₀ pos.ne']
  · intro z
    simpa [cone,g] using comp (1,z)

end SquareDisk

/-- Prescribed boundary values on the four edges of a square extend
to a parametrization of the closed domain, on the specified side. -/
theorem square_disk {U : Set Y} (op : IsOpen U) (conn : IsConnected U)
    (circle : Nonempty (frontier U ≃ₜ Circle)) {f : I × I → Y}
    (cf : ContinuousOn f squareBoundary) (inj : InjOn f squareBoundary)
    (img : f '' squareBoundary = frontier U) :
    ∃ F : I × I → Y, Continuous F ∧ Injective F ∧ range F = closure U ∧
      EqOn F f squareBoundary := by
  obtain ⟨p,hp⟩ := conn.nonempty
  have away : U ⊆ (frontier U)ᶜ :=
    fun _ h b => b.2 (op.interior_eq.symm ▸ h)
  have sideEq : side (frontier U) p = U := by
    refine Subset.antisymm ?_ (conn.isPreconnected.subset_connectedComponentIn hp away)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset op
      ⟨p,mem_connectedComponentIn (away hp),hp⟩ ?_
    rintro z ⟨cl,zs⟩
    by_contra outside
    exact side_sub _ _ zs ⟨cl,fun h => outside (interior_subset h)⟩
  obtain ⟨j,cj,oj,ij,ball,sph⟩ := side_disk_chart circle (away hp)
  rw [sideEq] at ball
  have emb := (IsOpenEmbedding.of_continuous_injective_isOpenMap cj ij oj).isEmbedding
  let h (z : squareBoundary) := invFun j (f z)
  have lift (z : squareBoundary) : j (h z) = f z := by
    apply invFun_eq
    have m : f z ∈ j '' Metric.sphere (0:ℂ) 1 := by
      rw [sph,← img]
      exact mem_image_of_mem _ z.property
    exact image_subset_range _ _ m
  have ch : Continuous h := emb.continuous_iff.mpr
    ((show j ∘ h = squareBoundary.domRestrict f from funext lift).symm ▸ cf.domRestrict)
  have ih : Injective h := fun a b e =>
    Subtype.ext (inj a.property b.property (((lift a).symm.trans (congrArg j e)).trans (lift b)))
  have rh : range h = Metric.sphere (0:ℂ) 1 := by
    apply ij.image_injective
    rw [← range_comp,sph,← img]
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w,w.property,(lift w).symm⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,lift _⟩
  obtain ⟨H,cH,iH,rH,bH⟩ := SquareDisk.fill ch ih rh
  refine ⟨j ∘ H,cj.comp cH,ij.comp iH,?_,?_⟩
  · rw [range_comp,rH,← ball]
    refine Subset.antisymm ?_ (closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall _ _).image cj).isClosed)
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact image_closure_subset_closure_image cj
  · intro z hz
    exact (congrArg j (bH ⟨z,hz⟩)).trans (lift _)

end Surface.Disk
end

