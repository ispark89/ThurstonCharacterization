/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.ReturnGeometry

@[expose] public section

/-! # Regular vertical returns

The return times to a horizontal cylinder core are isolated. A collision
within a regular vertical segment propagates in natural coordinates.
Reversal is impossible by local injectivity at the midpoint. A direct
collision gives an earlier return except for the two endpoints of a
simple periodic orbit.
-/

open Complex Set Filter Topology Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P}
  {D : Set ℂ} {f : ℂ → X}

/-- Point at signed height t on the vertical line based at x. -/
def verticalPoint (x t : ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I

@[simp] theorem verticalPoint_re (x t : ℝ) : (verticalPoint x t).re = x := by
  simp [verticalPoint]

@[simp] theorem verticalPoint_im (x t : ℝ) : (verticalPoint x t).im = t := by
  simp [verticalPoint]

theorem verticalPoint_continuous (x : ℝ) : Continuous (verticalPoint x) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem cylinder_core_isCompact (A : Cylinder P) : IsCompact A.core := by
  let g := fun t : ℝ => A.g (t:ℂ)
  have hs (t : ℝ) : (t:ℂ) ∈ strip A.h := by simp [strip,A.hpos]
  have ct : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (A.hol.continuousOn.continuousAt
      ((show IsOpen (strip A.h) from isOpen_lt continuous_im.abs continuous_const).mem_nhds
        (hs t))).comp (f := Complex.ofReal) continuous_ofReal.continuousAt
  have eq : A.core = g '' Icc 0 A.c := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨k,hk,-⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos t 0
    rw [zero_add] at hk
    refine ⟨t-k • A.c,⟨hk.1,hk.2.le⟩,(A.embedded _ (hs _) _ (hs _)).mpr ⟨-k,?_⟩⟩
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [eq]
  exact isCompact_Icc.image ct

omit [T2Space X] in
/-- A regular vertical trajectory crosses the horizontal core in
isolated points, including when the trajectory returns to its initial
point. No global injectivity assumption is required. -/
theorem NaturalDevelopment.isolated_core_hit (nf : NaturalDevelopment q D f) (od : IsOpen D)
    (A : Cylinder P) (hA : q.horizontal A) {x a : ℝ}
    (ha : verticalPoint x a ∈ D) (hit : f (verticalPoint x a) ∈ A.core) :
    ∀ᶠ t in 𝓝 a, f (verticalPoint x t) ∈ A.core → t = a := by
  obtain ⟨r,er⟩ := hit
  have os : IsOpen (strip A.h) := isOpen_lt continuous_im.abs continuous_const
  have hs (u : ℝ) : (u:ℂ) ∈ strip A.h := by simp [strip,A.hpos]
  have ng : NaturalDevelopment q (strip A.h) A.g := ⟨A.hol,A.avoids,hA⟩
  obtain ⟨s,ss,ev⟩ := nf.match_germs ng od os ha (hs r) er.symm
  let τ := fun z : ℂ => (r:ℂ)+s*(z-verticalPoint x a)
  have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have mem : τ (verticalPoint x a) ∈ strip A.h := by simpa [τ] using hs r
  have near : ∀ᶠ z in 𝓝 (verticalPoint x a), τ z ∈ strip A.h :=
    ct.continuousAt (os.mem_nhds mem)
  apply (verticalPoint_continuous x).continuousAt.tendsto.eventually (ev.and near) |>.mono
  rintro t ⟨he,ht⟩ ⟨w,hw⟩
  have eq : A.g (τ (verticalPoint x t)) = A.g (w:ℂ) := he.symm.trans hw.symm
  obtain ⟨k,hk⟩ := (A.embedded _ ht _ (hs w)).mp eq
  have kim := congrArg Complex.im hk
  rcases sq_eq_one_iff.mp ss with h|h <;> simp [τ,h] at kim <;> linarith

/-- Select the first intersection with the horizontal core after a. -/
theorem NaturalDevelopment.first_hit_time (nf : NaturalDevelopment q D f) (od : IsOpen D)
    (A : Cylinder P) (hA : q.horizontal A) {x a b : ℝ} (ab : a < b)
    (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (ha : f (verticalPoint x a) ∈ A.core) (hb : f (verticalPoint x b) ∈ A.core) :
    ∃ T ∈ Ioc a b, f (verticalPoint x T) ∈ A.core ∧
      ∀ t ∈ Ioo a T, f (verticalPoint x t) ∉ A.core := by
  have iso := nf.isolated_core_hit od A hA (seg a ⟨le_rfl,ab.le⟩) ha
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp iso
  have rab : a+r ≤ b := by
    by_contra! h
    exact ab.ne' (near (show dist b a < r from by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ab)]; linarith) hb)
  have ct : ContinuousOn (f ∘ verticalPoint x) (Icc (a+r) b) :=
    nf.hol.continuousOn.comp (verticalPoint_continuous x).continuousOn
      (fun t ht => seg t ⟨(le_add_of_nonneg_right hr.le).trans ht.1,ht.2⟩)
  let S := Icc (a+r) b ∩ (f ∘ verticalPoint x) ⁻¹' A.core
  have sc : IsClosed S := ct.preimage_isClosed_of_isClosed isClosed_Icc (cylinder_core_isCompact A).isClosed
  have sk : IsCompact S := isCompact_Icc.of_isClosed_subset sc inter_subset_left
  obtain ⟨T,hT,least⟩ := sk.exists_isLeast ⟨b,⟨rab,le_rfl⟩,hb⟩
  refine ⟨T,⟨(lt_add_of_pos_right a hr).trans_le hT.1.1,hT.1.2⟩,hT.2,?_⟩
  intro t ht hit
  rcases lt_or_ge t (a+r) with h|h
  · apply ht.1.ne'
    exact near (show dist t a < r from by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]; linarith) hit
  · exact (not_lt.mpr (least (show t ∈ S from ⟨⟨h,ht.2.le.trans hT.1.2⟩,hit⟩))) ht.2

/-- Propagate a symmetry of a regular development along any connected
set contained in the common domain of the two germs. -/
theorem NaturalDevelopment.propagate_affine_germ (nf : NaturalDevelopment q D f)
    (od : IsOpen D) {u v s : ℂ} (ss : s^2 = 1)
    (ev : f =ᶠ[𝓝 u] (f ∘ fun z => v+s*(z-u))) {K : Set ℂ}
    (hK : IsPreconnected K) (uk : u ∈ K) (sub : K ⊆ D)
    (map : MapsTo (fun z => v+s*(z-u)) K D) {p : ℂ} (hp : p ∈ K) :
    f =ᶠ[𝓝 p] (f ∘ fun z => v+s*(z-u)) := by
  let τ := fun z : ℂ => v+s*(z-u)
  let E := D ∩ τ ⁻¹' D
  let W := connectedComponentIn E u
  have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have oe : IsOpen E := od.inter (od.preimage ct)
  have wo : IsOpen W := oe.connectedComponentIn
  have we : W ⊆ E := connectedComponentIn_subset _ _
  have kw : K ⊆ W := hK.subset_connectedComponentIn uk (fun z hz => ⟨sub hz,map hz⟩)
  have nτ : NaturalDevelopment q (τ ⁻¹' D) (f ∘ τ) := by
    have he : τ = (fun z => s*(z-(u-s*v))) := by
      funext z
      dsimp [τ]
      linear_combination -v*ss
    rw [he]
    exact nf.affine_precomp od ss
  have eq : EqOn f (f ∘ τ) W :=
    holomorphic_eqOn_of_eventuallyEq wo isPreconnected_connectedComponentIn
      (nf.hol.mono (we.trans inter_subset_left)) (nτ.hol.mono (we.trans inter_subset_right))
      (kw uk) ev
  exact (show ∀ᶠ z in 𝓝 p, z ∈ W from wo.mem_nhds (kw hp)).mono fun z hz => eq hz

/-- A self-intersection of a unit vertical trajectory necessarily
preserves the direction. A half-turn would fix the midpoint and violate
local injectivity there. -/
theorem NaturalDevelopment.vertical_collision_translation (nf : NaturalDevelopment q D f)
    (od : IsOpen D) {x a b : ℝ} (ab : a < b)
    (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (hit : f (verticalPoint x a) = f (verticalPoint x b)) :
    f =ᶠ[𝓝 (verticalPoint x a)] (f ∘ fun z => verticalPoint x b+(z-verticalPoint x a)) := by
  let z := verticalPoint x
  obtain ⟨s,ss,ev⟩ := nf.match_germs nf od od (seg a ⟨le_rfl,ab.le⟩) (seg b ⟨ab.le,le_rfl⟩) hit
  rcases sq_eq_one_iff.mp ss with h|h
  · simpa only [h,one_mul] using ev
  · let τ := fun w : ℂ => z b+s*(w-z a)
    have action (t : ℝ) : τ (z t) = z (b-(t-a)) := by
      simp [τ,z,h,verticalPoint]
      ring
    let m := (a+b)/2
    have hm : m ∈ Icc a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
    have fix : τ (z m) = z m := by rw [action,show b-(m-a)=m by dsimp [m]; ring]
    let K := z '' Icc a b
    have hK : IsPreconnected K := isPreconnected_Icc.image z (verticalPoint_continuous x).continuousOn
    have sub : K ⊆ D := image_subset_iff.mpr seg
    have map : MapsTo τ K D := by
      rintro _ ⟨t,ht,rfl⟩
      rw [action]
      exact seg _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have eq : f =ᶠ[𝓝 (z m)] (f ∘ τ) :=
      nf.propagate_affine_germ od ss ev hK (mem_image_of_mem z ⟨le_rfl,ab.le⟩) sub map
        (mem_image_of_mem z hm)
    obtain ⟨U,uo,mu,_,inj⟩ := nf.locally_injective q od (seg m hm)
    have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have near : ∀ᶠ w in 𝓝 (z m), w ∈ U ∧ τ w ∈ U :=
      (show ∀ᶠ w in 𝓝 (z m), w ∈ U from uo.mem_nhds mu).and
        (ct.continuousAt (uo.mem_nhds (by rw [fix]; exact mu)))
    obtain ⟨w,⟨hw,huw,htw⟩,hne⟩ := (((eq.and near).filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (z m) ≤ 𝓝 (z m))).and self_mem_nhdsWithin).exists
    have fixed : w = τ w := inj huw htw hw
    exfalso
    apply hne
    change w = z m
    simp only [τ,h] at fixed fix
    linear_combination (fixed+fix)/2

/-- Every vertical collision between two times propagates back to
the beginning of the development. -/
theorem NaturalDevelopment.vertical_collision_period (nf : NaturalDevelopment q D f)
    (od : IsOpen D) {x a b c : ℝ} (ab : a ≤ b) (bc : b < c)
    (seg : ∀ t ∈ Icc a c, verticalPoint x t ∈ D)
    (hit : f (verticalPoint x b) = f (verticalPoint x c)) :
    f (verticalPoint x a) = f (verticalPoint x (a+(c-b))) := by
  let z := verticalPoint x
  have ev := nf.vertical_collision_translation od bc (fun t ht => seg t ⟨ab.trans ht.1,ht.2⟩) hit
  let τ := fun w : ℂ => z c+(1:ℂ)*(w-z b)
  have action (t : ℝ) : τ (z t) = z (t+(c-b)) := by
    simp [τ,z,verticalPoint]
    ring
  have eq : f =ᶠ[𝓝 (z b)] (f ∘ τ) := by simpa only [τ,z,one_mul] using ev
  let K := z '' Icc a b
  have hK : IsPreconnected K := isPreconnected_Icc.image z (verticalPoint_continuous x).continuousOn
  have sub : K ⊆ D := image_subset_iff.mpr (fun t ht => seg t ⟨ht.1,ht.2.trans bc.le⟩)
  have map : MapsTo τ K D := by
    rintro _ ⟨t,ht,rfl⟩
    rw [action]
    exact seg _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have eqa : f (z a) = f (τ (z a)) :=
    (nf.propagate_affine_germ od (s := 1) (v := z c) (by simp) eq hK
      (mem_image_of_mem z ⟨ab,le_rfl⟩) sub map (mem_image_of_mem z ⟨le_rfl,ab⟩)).eq_of_nhds
  rwa [action] at eqa

/-- A first return to the core is simple up to the possible
identification of its two endpoints. -/
theorem NaturalDevelopment.first_core_return (nf : NaturalDevelopment q D f) (od : IsOpen D)
    (A : Cylinder P) (hA : q.horizontal A) {x a b : ℝ} (ab : a < b)
    (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (ha : f (verticalPoint x a) ∈ A.core) (hb : f (verticalPoint x b) ∈ A.core) :
    ∃ T ∈ Ioc a b, f (verticalPoint x T) ∈ A.core ∧
      (∀ t ∈ Ioo a T, f (verticalPoint x t) ∉ A.core) ∧
      ∀ r s : ℝ, a ≤ r → r < s → s ≤ T →
        f (verticalPoint x r) = f (verticalPoint x s) → r = a ∧ s = T := by
  obtain ⟨T,hT,endT,inside⟩ := nf.first_hit_time od A hA ab seg ha hb
  refine ⟨T,hT,endT,inside,?_⟩
  intro r s ar rs st eq
  have initial := nf.vertical_collision_period od ar rs
    (fun t ht => seg t ⟨ht.1,ht.2.trans (st.trans hT.2)⟩) eq
  have bound : T ≤ a+(s-r) := by
    by_contra! h
    apply inside _ ⟨by linarith,h⟩
    rw [← initial]
    exact ha
  exact ⟨by linarith,by linarith⟩

omit [T2Space X] in
/-- Unit developments send neighborhoods to neighborhoods. -/
theorem NaturalDevelopment.map_nhds (nf : NaturalDevelopment q D f) (od : IsOpen D)
    {p : ℂ} (hp : p ∈ D) : Filter.map f (𝓝 p) = 𝓝 (f p) := by
  let e : Coordinate X := ⟨chartAt ℂ (f p),chart_mem_atlas _ _⟩
  have src : f p ∈ e.val.source := mem_chart_source _ _
  have an := analyticAt_chart_comp od nf.hol hp e src
  have dn : deriv (e.val ∘ f) p ≠ 0 := by
    intro h
    have unit := nf.unit p hp e src
    simp [h] at unit
  have h := (an.hasStrictDerivAt.hasStrictFDerivAt_equiv dn).map_nhds_eq_of_equiv
  have ev : e.val.symm ∘ e.val ∘ f =ᶠ[𝓝 p] f := by
    have c := (nf.hol.mdifferentiableAt (od.mem_nhds hp)).continuousAt
    filter_upwards [c (e.val.open_source.mem_nhds src)] with z hz
    exact e.val.left_inv hz
  rw [← Filter.map_congr ev,← Filter.map_map,h,Function.comp_apply,e.val.symm.map_nhds_eq (e.val.map_source src)]
  simp [e.val.left_inv src]

omit [T2Space X] in
/-- Local lifts of regular natural coordinates are open at the base. -/
theorem NaturalDevelopment.lift_image_mem_nhds {π : ℂ → X} {F : ℂ → ℂ}
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D)
    (cF : ContinuousOn F D) {p : ℂ} (hp : p ∈ D)
    (cp : ContinuousAt π (F p)) {U : Set ℂ} (nb : U ∈ 𝓝 (F p)) (inj : InjOn π U)
    {B : Set ℂ} (hb : B ∈ 𝓝 p) : F '' B ∈ 𝓝 (F p) := by
  let E := B ∩ F ⁻¹' U
  have ne : E ∈ 𝓝 p := inter_mem hb ((cF.continuousAt (od.mem_nhds hp)) nb)
  have ni : (π ∘ F) '' E ∈ 𝓝 (π (F p)) := by
    rw [← show (π ∘ F) p = π (F p) from rfl,← nf.map_nhds od hp]
    exact Filter.image_mem_map ne
  filter_upwards [nb,cp ni] with z hz h
  obtain ⟨w,hw,eq⟩ := h
  exact ⟨w,hw.1,inj hw.2 hz eq⟩

omit [T2Space X] in
/-- In source coordinates the full germ of the preimage of the core is
a horizontal line. -/
theorem NaturalDevelopment.core_preimage_germ (nf : NaturalDevelopment q D f) (od : IsOpen D)
    (A : Cylinder P) (hA : q.horizontal A) {p : ℂ} (hp : p ∈ D) (hit : f p ∈ A.core) :
    ∀ᶠ w in 𝓝 p, f w ∈ A.core ↔ w.im = p.im := by
  obtain ⟨r,er⟩ := hit
  have os : IsOpen (strip A.h) := isOpen_lt continuous_im.abs continuous_const
  have hs (u : ℝ) : (u:ℂ) ∈ strip A.h := by simp [strip,A.hpos]
  have ng : NaturalDevelopment q (strip A.h) A.g := ⟨A.hol,A.avoids,hA⟩
  obtain ⟨s,ss,ev⟩ := nf.match_germs ng od os hp (hs r) er.symm
  let τ := fun z : ℂ => (r:ℂ)+s*(z-p)
  have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have mem : τ p ∈ strip A.h := by simpa [τ] using hs r
  have near : ∀ᶠ z in 𝓝 p, τ z ∈ strip A.h := ct.continuousAt (os.mem_nhds mem)
  filter_upwards [ev,near] with w he ht
  have iz : (τ w).im = 0 ↔ w.im = p.im := by
    rcases sq_eq_one_iff.mp ss with h|h <;> simp [τ,h] <;> constructor <;> intro h' <;> linarith
  constructor
  · rintro ⟨v,hv⟩
    have eq : A.g (τ w) = A.g (v:ℂ) := he.symm.trans hv.symm
    obtain ⟨k,hk⟩ := (A.embedded _ ht _ (hs v)).mp eq
    exact iz.mp (by rw [hk]; simp)
  · intro hi
    exact ⟨(τ w).re,(congrArg A.g (show ((τ w).re:ℂ) = τ w by
      apply Complex.ext <;> simp [iz.mpr hi])).trans he.symm⟩

/-- A proper line separates the plane. A curve crossing it transversely
cannot close up after just one crossing. This local formulation uses the
two half-balls on the sides of the line in a crossing chart. -/
theorem proper_line_no_one_hit {u : ℝ → ℂ} (hu : IsClosedEmbedding u)
    {F : ℂ → ℂ} {p : ℂ} (ct : ∀ᶠ z in 𝓝 p, ContinuousAt F z)
    (openAt : ∀ B ∈ 𝓝 p, F '' B ∈ 𝓝 (F p))
    (axis : ∀ᶠ w in 𝓝 p, F w ∈ range u ↔ w.im = p.im)
    {L : Set ℂ} (lc : IsPreconnected L) (disj : ∀ w ∈ L, w ∉ range u)
    (above : ∀ B ∈ 𝓝 p, ∃ w ∈ B, p.im < w.im ∧ F w ∈ L)
    (below : ∀ B ∈ 𝓝 p, ∃ w ∈ B, w.im < p.im ∧ F w ∈ L) : False := by
  obtain ⟨h,ch,oh,zero,-⟩ := Surface.Covering.proper_line_signed_coordinate hu
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp (ct.and axis)
  let B := Metric.ball p r
  have bp : B ∈ 𝓝 p := Metric.ball_mem_nhds _ hr
  let U := B ∩ {w | p.im < w.im}
  let V := B ∩ {w | w.im < p.im}
  have uc : IsPreconnected (F '' U) :=
    ((convex_ball p r).inter (convex_halfSpace_im_gt p.im)).isPreconnected.image F
      (fun z hz => (near hz.1).1.continuousWithinAt)
  have vc : IsPreconnected (F '' V) :=
    ((convex_ball p r).inter (convex_halfSpace_im_lt p.im)).isPreconnected.image F
      (fun z hz => (near hz.1).1.continuousWithinAt)
  obtain ⟨v,vb,vi,vl⟩ := below B bp
  obtain ⟨w,wb,wi,wl⟩ := above B bp
  let S := L ∪ (F '' U) ∪ (F '' V)
  have sc : IsPreconnected S :=
    (lc.union (F w) wl (mem_image_of_mem F (show w ∈ U from ⟨wb,wi⟩)) uc).union (F v) (Or.inl vl)
      (mem_image_of_mem F (show v ∈ V from ⟨vb,vi⟩)) vc
  have sn (y : ℂ) (hy : y ∈ S) : h y ≠ 0 := by
    rw [Ne,← zero]
    rcases hy with (hy | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩
    · exact disj y hy
    · exact fun m => (show p.im < j.im from hj.2).ne' ((near hj.1).2.mp m)
    · exact fun m => (show j.im < p.im from hj.2).ne ((near hj.1).2.mp m)
  have sub (y : ℂ) (hy : y ∈ F '' B) (ne : h y ≠ 0) : y ∈ S := by
    obtain ⟨j,hj,rfl⟩ := hy
    have n : j.im ≠ p.im := fun e => ne ((zero _).mp ((near hj).2.mpr e))
    rcases lt_or_gt_of_ne n with h|h
    · exact Or.inr (mem_image_of_mem F ⟨hj,h⟩)
    · exact Or.inl (Or.inr (mem_image_of_mem F ⟨hj,h⟩))
  have hp : h (F p) = 0 := (zero _).mp (axis.self_of_nhds.mpr rfl)
  have hn := oh.image_mem_nhds (openAt B bp)
  rw [hp] at hn
  obtain ⟨_,⟨y,hy,rfl⟩,ny⟩ := mem_closure_iff_nhds.mp
    (show (0:ℝ) ∈ closure (Iio 0) by rw [closure_Iio]; exact le_rfl) _ hn
  obtain ⟨_,⟨z,hz,rfl⟩,pz⟩ := mem_closure_iff_nhds.mp
    (show (0:ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact le_rfl) _ hn
  change h y < 0 at ny
  change 0 < h z at pz
  obtain ⟨a,ha,za⟩ := sc.intermediate_value (sub _ hy ny.ne) (sub _ hz pz.ne') ch.continuousOn
    (show (0:ℝ) ∈ Icc (h y) (h z) from ⟨ny.le,pz.le⟩)
  exact sn _ ha za

/-- If the lifted horizontal core is a proper planar line, a regular
first-return lift has distinct endpoints. -/
theorem NaturalDevelopment.lift_first_return_ne {π : ℂ → X} {F : ℂ → ℂ}
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D)
    (cF : ContinuousOn F D)
    (proj : ∀ y : ℂ, ContinuousAt π y ∧ ∃ U ∈ 𝓝 y, InjOn π U)
    (A : Cylinder P) (hA : q.horizontal A)
    {u : ℝ → ℂ} (hu : IsClosedEmbedding u) (axis : range u ⊆ π ⁻¹' A.core)
    (lift : ∀ y ∈ range u, ∀ᶠ w in 𝓝 y, π w ∈ A.core → w ∈ range u)
    {x a b : ℝ} (ab : a < b) (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (ha : F (verticalPoint x a) ∈ range u)
    (inside : ∀ t ∈ Ioo a b, F (verticalPoint x t) ∉ range u) :
    F (verticalPoint x a) ≠ F (verticalPoint x b) := by
  let z := verticalPoint x
  have cz := verticalPoint_continuous x
  have da : z a ∈ D := seg a ⟨le_rfl,ab.le⟩
  have db : z b ∈ D := seg b ⟨ab.le,le_rfl⟩
  intro eq
  have c : ∀ᶠ w in 𝓝 (z a), ContinuousAt F w :=
    (show ∀ᶠ w in 𝓝 (z a), w ∈ D from od.mem_nhds da).mono fun w hw =>
      cF.continuousAt (od.mem_nhds hw)
  obtain ⟨cp,V,nb,inj⟩ := proj (F (z a))
  have openAt (B : Set ℂ) (hb : B ∈ 𝓝 (z a)) : F '' B ∈ 𝓝 (F (z a)) :=
    nf.lift_image_mem_nhds od cF da cp nb inj hb
  have line : ∀ᶠ w in 𝓝 (z a), F w ∈ range u ↔ w.im = (z a).im := by
    filter_upwards [nf.core_preimage_germ od A hA da (axis ha),
      (cF.continuousAt (od.mem_nhds da)).tendsto.eventually (lift _ ha)] with w hw hm
    exact ⟨fun h => hw.mp (axis h),fun h => hm (hw.mpr h)⟩
  let L := (F ∘ z) '' Ioo a b
  have lc : IsPreconnected L := isPreconnected_Ioo.image (F ∘ z)
    (cF.comp cz.continuousOn (fun t ht => seg t ⟨ht.1.le,ht.2.le⟩))
  have away : ∀ w ∈ L, w ∉ range u := by
    rintro _ ⟨t,ht,rfl⟩
    exact inside t ht
  apply proper_line_no_one_hit hu c openAt line lc away
  · intro B hb
    have ev : ∀ᶠ t in 𝓝 a, z t ∈ B := cz.continuousAt hb
    obtain ⟨t,ht,hm⟩ := ((ev.filter_mono (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)).and
      (show ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b from Ioo_mem_nhdsGT ab)).exists
    exact ⟨z t,ht,by simpa [z] using hm.1,mem_image_of_mem (F ∘ z) hm⟩
  · intro B hb
    let τ := fun w : ℂ => z b+(w-z a)
    have τc : Continuous τ := continuous_const.add (continuous_id.sub continuous_const)
    have τa : τ (z a) = z b := by simp [τ]
    have trans := nf.vertical_collision_translation od ab seg (congrArg π eq)
    have initial : ∀ᶠ w in 𝓝 (z a), F w ∈ V := (cF.continuousAt (od.mem_nhds da)) nb
    have last : ∀ᶠ w in 𝓝 (z a), F (τ w) ∈ V := by
      have h : ContinuousAt F (τ (z a)) := by rw [τa]; exact cF.continuousAt (od.mem_nhds db)
      exact (h.comp (f := τ) τc.continuousAt) (by rw [Function.comp_apply,τa,← eq]; exact nb)
    have ev : ∀ᶠ w in 𝓝 (z a), w ∈ B ∧ F w = F (τ w) := by
      filter_upwards [hb,initial,last,trans] with w hw hi hl he
      exact ⟨hw,inj hi hl he⟩
    have ev' := (show ContinuousAt z a from cz.continuousAt).tendsto.eventually ev
    have lt : a-(b-a) < a := by linarith
    obtain ⟨t,⟨ht,he⟩,hm⟩ := ((ev'.filter_mono (nhdsWithin_le_nhds : 𝓝[<] a ≤ 𝓝 a)).and
      (show ∀ᶠ t in 𝓝[<] a, t ∈ Ioo (a-(b-a)) a from Ioo_mem_nhdsLT lt)).exists
    have tt : τ (z t) = z (b+(t-a)) := by simp [τ,z,verticalPoint]; ring
    refine ⟨z t,ht,by simpa [z] using hm.2,?_⟩
    rw [he,tt]
    exact mem_image_of_mem (F ∘ z) (show b+(t-a) ∈ Ioo a b from ⟨by linarith [hm.1],by linarith [hm.2]⟩)

/-- Propagate a collision in the lift to the initial point, by
uniqueness of lifts along the common vertical interval. -/
theorem NaturalDevelopment.lift_collision_period {π : ℂ → X} {F : ℂ → ℂ}
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D)
    (cF : ContinuousOn F D)
    (proj : ∀ y : ℂ, ContinuousAt π y ∧ ∃ U ∈ 𝓝 y, InjOn π U)
    {x a b c : ℝ} (ab : a ≤ b) (bc : b < c)
    (seg : ∀ t ∈ Icc a c, verticalPoint x t ∈ D)
    (hit : F (verticalPoint x b) = F (verticalPoint x c)) :
    F (verticalPoint x a) = F (verticalPoint x (a+(c-b))) := by
  have il : IsLocallyInjective π := by
    intro y
    obtain ⟨U,hU,inj⟩ := (proj y).2
    obtain ⟨W,sub,wo,yw⟩ := mem_nhds_iff.mp hU
    exact ⟨W,wo,yw,inj.mono sub⟩
  let z := verticalPoint x
  let g := fun t => F (z t)
  let h := fun t => F (z (t+(c-b)))
  have cg : ContinuousOn g (Icc a b) := cF.comp (verticalPoint_continuous x).continuousOn
    (fun t ht => seg t ⟨ht.1,ht.2.trans bc.le⟩)
  have ch : ContinuousOn h (Icc a b) :=
    cF.comp ((verticalPoint_continuous x).comp (continuous_id.add continuous_const)).continuousOn
      (fun t ht => seg (t+(c-b)) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have eg : EqOn (π ∘ g) (π ∘ h) (Icc a b) := by
    intro t ht
    exact nf.vertical_collision_period od ht.2 bc
      (fun w hw => seg w ⟨ht.1.trans hw.1,hw.2⟩) (congrArg π hit)
  have hb : g b = h b := by simpa [g,h,z,show b+(c-b)=c by ring] using hit
  exact (T2Space.isSeparatedMap π).eqOn_of_comp_eqOn il isPreconnected_Icc cg ch eg
    (show b ∈ Icc a b from ⟨ab,le_rfl⟩) hb (show a ∈ Icc a b from ⟨le_rfl,ab⟩)

/-- A regular vertical return to a specified proper lift of the core
contains a simple first return to that same lift. The segment may meet
other lifts of the core, as occurs in a universal covering plane. -/
theorem NaturalDevelopment.first_lifted_return {π : ℂ → X} {F : ℂ → ℂ}
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D)
    (cF : ContinuousOn F D)
    (proj : ∀ y : ℂ, ContinuousAt π y ∧ ∃ U ∈ 𝓝 y, InjOn π U)
    (A : Cylinder P) (hA : q.horizontal A)
    {u : ℝ → ℂ} (hu : IsClosedEmbedding u) (axis : range u ⊆ π ⁻¹' A.core)
    (lift : ∀ y ∈ range u, ∀ᶠ w in 𝓝 y, π w ∈ A.core → w ∈ range u)
    {x a b : ℝ} (ab : a < b) (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (ha : F (verticalPoint x a) ∈ range u) (hb : F (verticalPoint x b) ∈ range u) :
    ∃ T ∈ Ioc a b, F (verticalPoint x T) ∈ range u ∧
      (∀ t ∈ Ioo a T, F (verticalPoint x t) ∉ range u) ∧
      InjOn (F ∘ verticalPoint x) (Icc a T) := by
  let z := verticalPoint x
  have iso := nf.isolated_core_hit od A hA (seg a ⟨le_rfl,ab.le⟩) (axis ha)
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp iso
  have rab : a+r ≤ b := by
    by_contra! h
    exact ab.ne' (near (show dist b a < r from by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ab)]; linarith) (axis hb))
  let s := a+r/2
  have asp : a < s := by dsimp [s]; linarith
  have sb : s < b := by dsimp [s]; linarith
  have away (t : ℝ) (ht : t ∈ Ioc a s) : F (z t) ∉ range u := by
    intro h
    have hdist : dist t a < r := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      dsimp [s] at ht
      linarith [ht.2]
    exact ht.1.ne' (near hdist (axis h))
  have ct : ContinuousOn (F ∘ z) (Icc s b) :=
    cF.comp (verticalPoint_continuous x).continuousOn
      (fun t ht => seg t ⟨asp.le.trans ht.1,ht.2⟩)
  obtain ⟨T,hT,pre,_,out⟩ := first_exit_interval sb.le ct hu.isClosed_range.isOpen_compl
    (away s ⟨asp,le_rfl⟩) (show (F ∘ z) b ∉ (range u)ᶜ from fun h => h hb)
  have aT := asp.trans hT.1
  have inside (t : ℝ) (ht : t ∈ Ioo a T) : F (z t) ∉ range u := by
    rcases le_or_gt t s with h|h
    · exact away t ⟨ht.1,h⟩
    · exact pre t ⟨h.le,ht.2⟩
  have ne := nf.lift_first_return_ne od cF proj A hA hu axis lift aT
    (fun t ht => seg t ⟨ht.1,ht.2.trans hT.2⟩) ha inside
  have distinct (j k : ℝ) (aj : a ≤ j) (jk : j < k) (kt : k ≤ T) : F (z j) ≠ F (z k) := by
    intro eq
    have initial := nf.lift_collision_period od cF proj aj jk
      (fun t ht => seg t ⟨ht.1,ht.2.trans (kt.trans hT.2)⟩) eq
    have bound : T ≤ a+(k-j) := by
      by_contra! h
      apply inside _ ⟨by linarith,h⟩
      exact initial ▸ ha
    have same : a+(k-j) = T := by linarith
    rw [same] at initial
    exact ne initial
  refine ⟨T,⟨aT,hT.2⟩,not_not.mp out,inside,?_⟩
  intro j hj k hk eq
  rcases lt_trichotomy j k with h|h|h
  · exact (distinct j k hj.1 h hk.2 eq).elim
  · exact h
  · exact (distinct k j hk.1 h hj.2 eq.symm).elim

/-- The first lifted vertical return cuts off an actual compact embedded
disk in the covering plane. Its boundary lies on the lifted vertical
segment and the lifted horizontal core. -/
theorem NaturalDevelopment.lifted_return_disk {π : ℂ → X} {F : ℂ → ℂ}
    (nf : NaturalDevelopment q D (π ∘ F)) (od : IsOpen D)
    (cF : ContinuousOn F D)
    (proj : ∀ y : ℂ, ContinuousAt π y ∧ ∃ U ∈ 𝓝 y, InjOn π U)
    (A : Cylinder P) (hA : q.horizontal A)
    {u : ℝ → ℂ} (hu : IsClosedEmbedding u) (axis : range u ⊆ π ⁻¹' A.core)
    (lift : ∀ y ∈ range u, ∀ᶠ w in 𝓝 y, π w ∈ A.core → w ∈ range u)
    {x a b : ℝ} (ab : a < b) (seg : ∀ t ∈ Icc a b, verticalPoint x t ∈ D)
    (ha : F (verticalPoint x a) ∈ range u) (hb : F (verticalPoint x b) ∈ range u) :
    ∃ T ∈ Ioc a b, F (verticalPoint x T) ∈ range u ∧
      (∀ t ∈ Ioo a T, F (verticalPoint x t) ∉ range u) ∧
      InjOn (F ∘ verticalPoint x) (Icc a T) ∧
      ∃ B : Set ℂ, Nonempty (Surface.Disk.UnitDisk ≃ₜ B) ∧
        (F ∘ verticalPoint x) '' Icc a T ⊆ frontier B ∧
        frontier B ⊆ (F ∘ verticalPoint x) '' Icc a T ∪ range u ∧
        Disjoint (interior B) ((F ∘ verticalPoint x) '' Icc a T ∪ range u) := by
  obtain ⟨T,hT,endT,inside,inj⟩ := nf.first_lifted_return od cF proj A hA hu axis lift ab seg ha hb
  refine ⟨T,hT,endT,inside,inj,?_⟩
  let k := fun t : unitInterval => a+t.val*(T-a)
  have ck : Continuous k := continuous_const.add (continuous_subtypeVal.mul continuous_const)
  have k0 : k 0 = a := by simp [k]
  have k1 : k 1 = T := by simp [k]
  have mono : StrictMono k := fun i j h =>
    add_lt_add_right (mul_lt_mul_of_pos_right (show (i:ℝ) < (j:ℝ) from h) (sub_pos.mpr hT.1)) a
  have bounds (t : unitInterval) : k t ∈ Icc a T := by
    rw [← k0,← k1]
    exact ⟨mono.monotone (unitInterval.nonneg _),mono.monotone (unitInterval.le_one _)⟩
  have rk : range k = Icc a T := by
    refine Subset.antisymm (range_subset_iff.mpr bounds) ?_
    rw [← k0,← k1]
    exact intermediate_value_univ 0 1 ck
  let γ := (F ∘ verticalPoint x) ∘ k
  have cγ : Continuous γ := cF.comp_continuous ((verticalPoint_continuous x).comp ck)
    (fun t => seg _ ⟨(bounds t).1,(bounds t).2.trans hT.2⟩)
  have iγ : Function.Injective γ := fun i j h => mono.injective (inj (bounds i) (bounds j) h)
  have l : γ 0 ∈ range u := by change F (verticalPoint x (k 0)) ∈ _; rwa [k0]
  have r : γ 1 ∈ range u := by change F (verticalPoint x (k 1)) ∈ _; rwa [k1]
  have interior_miss (t : unitInterval) (t0 : t ≠ 0) (t1 : t ≠ 1) : γ t ∉ range u := by
    apply inside
    rw [← k0,← k1]
    exact ⟨mono (lt_of_le_of_ne (unitInterval.nonneg t) t0.symm),
      mono (lt_of_le_of_ne (unitInterval.le_one t) t1)⟩
  have eq : range γ = (F ∘ verticalPoint x) '' Icc a T := by
    rw [← rk,← range_comp]
  obtain ⟨B,disk,b1,b2,b3⟩ := Surface.Bigon.proper_line_return_disk hu γ cγ iγ l r interior_miss
  rw [eq] at b1 b2 b3
  exact ⟨B,disk,b1,b2,b3⟩

end RiemannSurface.Flat
