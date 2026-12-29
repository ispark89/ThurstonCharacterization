/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.MetricVoronoi
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped UpperHalfPlane
noncomputable section
namespace Surface.Disk

/-- Projective coordinates of the upper half-plane in the Klein disk. -/
def kleinDen (z : ℍ) : ℝ := z.re^2 + z.im^2 + 1

theorem kleinDen_pos (z : ℍ) : 0 < kleinDen z := by
  unfold kleinDen
  positivity

def klein (z : ℍ) : ℂ :=
  ⟨2*z.re/kleinDen z,(z.re^2+z.im^2-1)/kleinDen z⟩

theorem klein_defect (z : ℍ) :
    1 - Complex.normSq (klein z) = (2*z.im/kleinDen z)^2 := by
  have nz := (kleinDen_pos z).ne'
  simp only [klein,Complex.normSq_apply]
  field_simp
  unfold kleinDen
  ring

theorem klein_one_sub (z : ℍ) : 1-(klein z).im = 2/kleinDen z := by
  have nz := (kleinDen_pos z).ne'
  change 1-(z.re^2+z.im^2-1)/kleinDen z = _
  field_simp
  unfold kleinDen
  ring

theorem klein_inside (z : ℍ) : klein z ∈ ball (0:ℂ) 1 := by
  apply Surface.Collar.Holonomy.inside.mpr
  have h : 0 < 2*z.im/kleinDen z := div_pos (mul_pos two_pos z.im_pos) (kleinDen_pos z)
  linarith [klein_defect z, sq_pos_of_pos h]

theorem klein_continuous : Continuous klein := by
  unfold klein kleinDen
  have ne (z : ℍ) : z.re^2 + z.im^2 + 1 ≠ 0 := by positivity
  have eq : (fun z : ℍ => (⟨2*z.re/(z.re^2+z.im^2+1),(z.re^2+z.im^2-1)/(z.re^2+z.im^2+1)⟩ : ℂ)) =
      (fun z : ℍ => ((2*z.re/(z.re^2+z.im^2+1) : ℝ) : ℂ) +
        (((z.re^2+z.im^2-1)/(z.re^2+z.im^2+1) : ℝ) : ℂ)*Complex.I) := by
    funext z
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,add_zero,sub_zero]
  rw [eq]
  fun_prop (disch := assumption)

local notation "KD" => Metric.ball (0:ℂ) 1

theorem klein_disk_sq (w : KD) : 0 < 1-w.val.re^2-w.val.im^2 := by
  have h := Surface.Collar.Holonomy.inside.mp w.property
  rw [Complex.normSq_apply] at h
  nlinarith

theorem klein_disk_im (w : KD) : 0 < 1-w.val.im := by
  nlinarith [klein_disk_sq w,sq_nonneg w.val.re]

def unklein (w : KD) : ℍ :=
  ⟨⟨w.val.re/(1-w.val.im),Real.sqrt (1-w.val.re^2-w.val.im^2)/(1-w.val.im)⟩,
    div_pos (Real.sqrt_pos.mpr (klein_disk_sq w)) (klein_disk_im w)⟩

theorem unklein_continuous : Continuous unklein := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have ne (w : KD) : 1-w.val.im ≠ 0 := (klein_disk_im w).ne'
  change Continuous (fun w : KD => (⟨w.val.re/(1-w.val.im),
    Real.sqrt (1-w.val.re^2-w.val.im^2)/(1-w.val.im)⟩ : ℂ))
  have eq : (fun w : KD => (⟨w.val.re/(1-w.val.im),
      Real.sqrt (1-w.val.re^2-w.val.im^2)/(1-w.val.im)⟩ : ℂ)) =
      (fun w : KD => ((w.val.re/(1-w.val.im) : ℝ) : ℂ) +
        ((Real.sqrt (1-w.val.re^2-w.val.im^2)/(1-w.val.im) : ℝ) : ℂ)*Complex.I) := by
    funext w
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,add_zero,sub_zero]
  rw [eq]
  fun_prop (disch := assumption)

theorem unklein_klein (z : ℍ) : unklein ⟨klein z,klein_inside z⟩ = z := by
  have nd := (kleinDen_pos z).ne'
  have root : Real.sqrt (1-(klein z).re^2-(klein z).im^2) = 2*z.im/kleinDen z := by
    have eq : 1-(klein z).re^2-(klein z).im^2 = (2*z.im/kleinDen z)^2 := by
      have h := klein_defect z
      rw [Complex.normSq_apply] at h
      linarith
    rw [eq,Real.sqrt_sq_eq_abs,abs_of_pos (div_pos (mul_pos two_pos z.im_pos) (kleinDen_pos z))]
  apply UpperHalfPlane.ext_re_im
  · change (klein z).re/(1-(klein z).im) = z.re
    rw [klein_one_sub]
    change (2*z.re/kleinDen z)/(2/kleinDen z) = z.re
    field_simp
  · change Real.sqrt (1-(klein z).re^2-(klein z).im^2)/(1-(klein z).im) = z.im
    rw [root,klein_one_sub]
    field_simp

theorem klein_unklein (w : KD) : klein (unklein w) = w.val := by
  have ne := (klein_disk_im w).ne'
  have sq := Real.sq_sqrt (klein_disk_sq w).le
  have q : (unklein w).re^2+(unklein w).im^2 = (1+w.val.im)/(1-w.val.im) := by
    change (w.val.re/(1-w.val.im))^2+(Real.sqrt (1-w.val.re^2-w.val.im^2)/(1-w.val.im))^2 = _
    rw [div_pow,div_pow,sq]
    field_simp
    ring
  have d : kleinDen (unklein w) = 2/(1-w.val.im) := by
    unfold kleinDen
    rw [q]
    field_simp
    ring
  apply Complex.ext
  · change 2*(unklein w).re/kleinDen (unklein w) = w.val.re
    rw [d]
    change 2*(w.val.re/(1-w.val.im))/(2/(1-w.val.im)) = w.val.re
    field_simp
  · change ((unklein w).re^2+(unklein w).im^2-1)/kleinDen (unklein w) = w.val.im
    rw [q,d]
    field_simp
    ring

def kleinHomeomorph : ℍ ≃ₜ KD where
  toFun z := ⟨klein z,klein_inside z⟩
  invFun := unklein
  left_inv := unklein_klein
  right_inv w := Subtype.ext (klein_unklein w)
  continuous_toFun := klein_continuous.subtype_mk _
  continuous_invFun := unklein_continuous

theorem klein_openEmbedding : IsOpenEmbedding klein :=
  isOpen_ball.isOpenEmbedding_subtypeVal.comp kleinHomeomorph.isOpenEmbedding

theorem klein_range : range klein = KD := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact klein_inside z
  · intro hw
    exact ⟨unklein ⟨w,hw⟩,klein_unklein ⟨w,hw⟩⟩

/-- The scaled cosh of hyperbolic distance is affine in Klein coordinates. -/
def kleinAffine (a : ℍ) (w : ℂ) : ℝ :=
  (1+w.im+(a.re^2+a.im^2)*(1-w.im)-2*a.re*w.re)/a.im

theorem klein_cosh (z a : ℍ) :
    4*z.im/kleinDen z * Real.cosh (dist z a) = kleinAffine a (klein z) := by
  rw [UpperHalfPlane.cosh_dist,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,kleinAffine,klein]
  have d := (kleinDen_pos z).ne'
  have h := z.im_pos.ne'
  have k := a.im_pos.ne'
  field_simp
  unfold kleinDen
  ring

theorem klein_dist_le (z a b : ℍ) :
    dist z a ≤ dist z b ↔ kleinAffine a (klein z) ≤ kleinAffine b (klein z) := by
  rw [← klein_cosh z a,← klein_cosh z b,mul_le_mul_iff_right₀
    (div_pos (mul_pos (by norm_num) z.im_pos) (kleinDen_pos z)),Real.cosh_le_cosh,
    abs_of_nonneg dist_nonneg,abs_of_nonneg dist_nonneg]

theorem klein_affine_mix (a : ℍ) (x y : ℂ) (s t : ℝ) (hst : s+t=1) :
    kleinAffine a (s • x+t • y) = s*kleinAffine a x+t*kleinAffine a y := by
  unfold kleinAffine
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have ne := a.im_pos.ne'
  field_simp
  linear_combination (-(1+a.re^2+a.im^2))*hst

theorem klein_voronoi_image (L : Set ℍ) (a : ℍ) :
    klein '' metricVoronoi L a = KD ∩ {w | ∀ b ∈ L, kleinAffine a w ≤ kleinAffine b w} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨klein_inside z,fun b hb => (klein_dist_le z a b).mp (hz b hb)⟩
  · rintro ⟨hw,ineq⟩
    let z := unklein ⟨w,hw⟩
    have e : klein z = w := klein_unklein ⟨w,hw⟩
    refine ⟨z,fun b hb => (klein_dist_le z a b).mpr (e.symm ▸ ?_),e⟩
    exact ineq b hb

theorem klein_voronoi_convex (L : Set ℍ) (a : ℍ) : Convex ℝ (klein '' metricVoronoi L a) := by
  rw [klein_voronoi_image]
  intro x hx y hy s t hs ht hst
  refine ⟨convex_ball _ _ hx.1 hy.1 hs ht hst,fun b hb => ?_⟩
  rw [klein_affine_mix a x y s t hst,klein_affine_mix b x y s t hst]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 b hb) hs) (mul_le_mul_of_nonneg_left (hy.2 b hb) ht)

/-- If an affine bisector has a whole open neighborhood on one side,
a point of equality in that neighborhood forces equality everywhere.
Use a short real segment from the point in the direction of a point
where the inequality fails. -/
theorem klein_voronoi_strict (L : Set ℍ) (a b z : ℍ) (hb : b ∈ L) (ne : a ≠ b)
    (hz : z ∈ interior (metricVoronoi L a)) : dist z a < dist z b := by
  have le := (interior_subset hz) b hb
  by_contra! bad
  have eq := le_antisymm le bad
  have tie : kleinAffine a (klein z) = kleinAffine b (klein z) :=
    le_antisymm ((klein_dist_le z a b).mp le) ((klein_dist_le z b a).mp bad)
  let O := klein '' interior (metricVoronoi L a)
  have op : IsOpen O := klein_openEmbedding.isOpenMap _ isOpen_interior
  have mem : klein z ∈ O := mem_image_of_mem _ hz
  let f (t : ℝ) : ℂ := (1-t) • klein z + t • klein b
  have cf : Continuous f := by fun_prop
  have ef : f 0 = klein z := by simp [f]
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ O := by
    apply nhdsWithin_le_nhds
    exact cf.continuousAt.eventually (op.eventually_mem (ef.symm ▸ mem))
  obtain ⟨t,ht,tp⟩ := (ev.and self_mem_nhdsWithin).exists
  have pos : 0 < t := tp
  obtain ⟨w,hw,e⟩ := ht
  have h := (klein_dist_le w a b).mp ((interior_subset hw) b hb)
  rw [e,show f t = (1-t) • klein z+t • klein b from rfl,
    klein_affine_mix a _ _ _ _ (by ring),klein_affine_mix b _ _ _ _ (by ring),tie] at h
  have bad' : ¬ kleinAffine a (klein b) ≤ kleinAffine b (klein b) := by
    rw [← klein_dist_le,dist_self]
    exact (dist_pos.mpr ne.symm).not_ge
  exact bad' (le_of_mul_le_mul_left (by linarith : t*kleinAffine a (klein b) ≤ t*kleinAffine b (klein b)) pos)

/-- An open planar coordinate embedding suffices: there is no need to
extend the projection outside the coordinate domain. Transport the
convex-disk parametrization through the chart and the compact injective
projection. -/
theorem convex_cell_of_open_embedding {E S : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace S] [T2Space S] {K : E → ℂ} (emb : IsOpenEmbedding K)
    {T : E → S} (ct : Continuous T) (ot : IsOpenMap T)
    {B W : Set E} (cp : IsCompact B) (conv : Convex ℝ (K '' B))
    (op : IsOpen W) (sub : B ⊆ W) (inj : InjOn T W)
    {a : E} (ha : a ∈ interior B) :
    ∃ D : IsotopyCell S, D.A = T '' B ∧ interior D.A = T '' interior B ∧
      (D.e diskCenter).val = T a := by
  have kint (x : E) : K x ∈ interior (K '' B) ↔ x ∈ interior B := by
    change x ∈ K ⁻¹' interior (K '' B) ↔ _
    rw [emb.isOpenMap.preimage_interior_eq_interior_preimage emb.continuous,
      emb.injective.preimage_image]
  obtain ⟨C,ec,ic,cc⟩ := convex_projected_cell (T := id) continuous_id (Homeomorph.refl ℂ).isOpenMap
    (cp.image emb.continuous) conv isOpen_univ (subset_univ _) (fun _ _ _ _ h => h)
    ((kint a).mpr ha)
  rw [image_id] at ec
  let A := T '' B
  have cl : IsClosed A := (cp.image ct).isClosed
  have it (z : E) (hz : z ∈ B) : T z ∈ interior A ↔ z ∈ interior B := by
    constructor
    · intro hz'
      have O : IsOpen (W ∩ T ⁻¹' interior A) := op.inter (isOpen_interior.preimage ct)
      have inc : W ∩ T ⁻¹' interior A ⊆ B := by
        rintro w ⟨hw,hw'⟩
        obtain ⟨v,hv,e⟩ := interior_subset hw'
        exact (inj (sub hv) hw e) ▸ hv
      exact interior_mono inc (O.interior_eq.symm ▸ (show z ∈ W ∩ T ⁻¹' interior A from ⟨sub hz,hz'⟩))
    · intro hz'
      exact (isOpenMap_iff_image_interior.mp ot B) (mem_image_of_mem T hz')
  have Aint : interior A = T '' interior B := by
    refine Subset.antisymm ?_ (isOpenMap_iff_image_interior.mp ot B)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := interior_subset hx
    exact ⟨z,(it z hz).mp hx,rfl⟩
  let e₁ : B ≃ₜ K '' B := emb.isEmbedding.homeomorphImage B
  let q : B → S := fun x => T x.val
  let : CompactSpace B := isCompact_iff_compactSpace.mp cp
  have cq : Continuous q := ct.comp continuous_subtypeVal
  have iq : Injective q := fun x y eq => Subtype.ext (inj (sub x.property) (sub y.property) eq)
  have rq : range q = A := by rw [show q = T ∘ Subtype.val from rfl,range_comp,Subtype.range_coe]
  let e₂ : B ≃ₜ A := (cq.isClosedEmbedding iq).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rq)
  let h : UnitDisk ≃ₜ B := (C.e.trans (Homeomorph.setCongr ec)).trans e₁.symm
  have kh (z : UnitDisk) : K (h z).val = (C.e z).val := by
    change (e₁ (h z)).val = _
    exact congrArg Subtype.val (e₁.apply_symm_apply ((Homeomorph.setCongr ec) (C.e z)))
  let e := h.trans e₂
  have eh (z : UnitDisk) : (e z).val = T (h z).val := rfl
  refine ⟨⟨A,e,?_⟩,rfl,Aint,?_⟩
  · intro z
    rw [frontier,cl.closure_eq,Set.mem_sdiff,eh,it _ (h z).property,← kint,kh,← ec]
    have ebd := C.boundary z
    rw [frontier,C.closed.closure_eq,Set.mem_sdiff] at ebd
    constructor
    · intro ht
      exact ebd.mp ⟨(C.e z).property,ht.2⟩
    · intro ht
      exact ⟨(e z).property,(ebd.mpr ht).2⟩
  · rw [eh]
    have key : (h diskCenter).val = a := emb.injective (by rw [kh,cc]; rfl)
    rw [key]

theorem klein_projected_voronoi_cell {S : Type} [TopologicalSpace S] [T2Space S]
    {T : ℍ → S} (ct : Continuous T) (ot : IsOpenMap T)
    (L : Set ℍ) (a : ℍ) {r : ℝ}
    (cp : IsCompact (metricVoronoi L a)) (ha : a ∈ interior (metricVoronoi L a))
    (small : metricVoronoi L a ⊆ ball a r) (inj : InjOn T (ball a r)) :
    ∃ D : IsotopyCell S, D.A = T '' metricVoronoi L a ∧
      interior D.A = T '' interior (metricVoronoi L a) ∧
      (D.e diskCenter).val = T a :=
  convex_cell_of_open_embedding klein_openEmbedding ct ot cp (klein_voronoi_convex L a)
    isOpen_ball small inj ha

end Surface.Disk
end
