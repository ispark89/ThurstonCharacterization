/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ReturnCoverage

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X} {H : ℝ}

/-- Opposite germs at the section. The reversal changes both coordinates. -/
def bilateral (D E : Set ℂ) (f g : ℂ → X) (J : Set X) (H : ℝ) :=
  swept D f J H ∪ swept E g J H

variable {E : Set ℂ} {g : ℂ → X}

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem section_in_closed_sweep (op : IsOpen D) (nd : NaturalDevelopment q D f)
    {y : ℝ} (hy : y ∈ Ioo 0 H) (dom : xy 0 y ∈ D)
    (tr : ∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J → z.re = 0) :
    f (xy 0 y) ∈ closure (swept D f J H) := by
  have ct : Continuous (fun t => xy t y) := by unfold xy; fun_prop
  have c := (nd.hol.mdifferentiableAt (op.mem_nhds dom)).continuousAt.comp
    (f := fun t => xy t y) ct.continuousAt
  apply mem_closure_of_tendsto (c.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have near : ∀ᶠ t in 𝓝 (0:ℝ), xy t y ∈ D ∧ (f (xy t y) ∈ J → (xy t y).re = 0) :=
    ct.continuousAt.eventually ((op.eventually_mem dom).and tr)
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [Ioo_mem_nhdsGT rp] with t ht
  have h (s : ℝ) (hs : s ∈ Icc 0 t) := b (y := s)
    (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hs.2.trans_lt ht.2)
  exact ⟨y,hy,t,ht.1,fun s hs => (h s hs).1,fun s hs hit =>
    hs.1.ne' (by simpa [xy] using (h s ⟨hs.1.le,hs.2⟩).2 hit),rfl⟩

omit [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem forward_side (op : IsOpen D) {y : ℝ} (hy : y ∈ Ioo 0 H) (dom : xy 0 y ∈ D)
    (tr : ∀ᶠ z in 𝓝 (xy 0 y), f z ∈ J → z.re = 0) :
    ∀ᶠ z in 𝓝 (xy 0 y), 0 < z.re → f z ∈ swept D f J H := by
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp ((op.eventually_mem dom).and tr)
  have iy : (xy 0 y).im ∈ Ioo 0 H := by simpa [xy] using hy
  filter_upwards [Metric.ball_mem_nhds (xy 0 y) (half_pos rp),
    continuous_im.continuousAt.eventually (isOpen_Ioo.eventually_mem iy)] with z hz zi zp
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have re := (abs_re_le_norm (z - xy 0 y)).trans_lt hz
  have im := (abs_im_le_norm (z - xy 0 y)).trans_lt hz
  simp [xy] at re im
  have h (s : ℝ) (hs : s ∈ Icc 0 z.re) := b (y := xy s z.im) (by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
    simp [xy,abs_of_nonneg hs.1]
    linarith [hs.2,le_abs_self z.re])
  exact ⟨z.im,zi,z.re,zp,fun s hs => (h s hs).1,fun s hs hit =>
    hs.1.ne' (by simpa [xy] using (h s ⟨hs.1.le,hs.2⟩).2 hit),
    congrArg f (re_add_im z)⟩

omit [T2Space X] in
theorem seam_interior (op : IsOpen D) (nd : NaturalDevelopment q D f)
    (oe : IsOpen E) {y : ℝ} (hy : y ∈ Ioo 0 H)
    (dom : ∀ w ∈ Ioo 0 H, xy 0 w ∈ D)
    (tr : ∀ w ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 w), f z ∈ J → z.re = 0)
    (back : xy 0 (H-y) ∈ E)
    (rev : ∀ᶠ z in 𝓝 (xy 0 (H-y)), g z ∈ J → z.re = 0)
    (matchg : f =ᶠ[𝓝 (xy 0 y)] (g ∘ fun z => xy 0 H - z)) :
    f (xy 0 y) ∈ interior (closure (bilateral D E f g J H)) := by
  rw [mem_interior_iff_mem_nhds,← nd.map_nhds op (dom y hy),Filter.mem_map]
  let τ := fun z => xy 0 H - z
  have tc : Tendsto τ (𝓝 (xy 0 y)) (𝓝 (xy 0 (H-y))) := by
    have e : xy 0 (H-y) = τ (xy 0 y) := by simp [τ,xy]; ring
    rw [e]; exact (continuous_const.sub continuous_id).continuousAt
  have by' : H-y ∈ Ioo 0 H := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have iy : (xy 0 y).im ∈ Ioo 0 H := by simpa [xy] using hy
  filter_upwards [forward_side op hy (dom y hy) (tr y hy),
    tc.eventually (forward_side oe by' back rev),matchg,
    continuous_im.continuousAt.eventually (isOpen_Ioo.eventually_mem iy)] with z a b e zi
  change f z ∈ closure (swept D f J H ∪ swept E g J H)
  rcases lt_trichotomy z.re 0 with h|h|h
  · rw [e]; exact subset_closure (Or.inr (b (by simpa [τ,xy] using h)))
  · have ez : xy 0 z.im = z := by simpa [xy,h] using re_add_im z
    exact closure_mono subset_union_left (ez ▸ section_in_closed_sweep op nd zi
      (dom _ zi) (tr _ zi))
  · exact subset_closure (Or.inl (a h))


/-- In a natural flow box missing the section, membership in one return
rectangle is constant along each horizontal plaque. -/
theorem ReturnBox.plaque (R : ReturnBox q J) (op : IsOpen D)
    (nd : NaturalDevelopment q D f) {a b y : ℝ}
    (seg : ∀ t ∈ uIcc a b, xy t y ∈ D ∧ f (xy t y) ∉ J)
    (hit : f (xy a y) ∈ R.region) : f (xy b y) ∈ R.region := by
  obtain ⟨w,hw,ew⟩ := hit
  obtain ⟨s,ss,ev⟩ := nd.match_germs R.nat op R.op
    (seg a left_mem_uIcc).1 (R.domain_sub hw) ew.symm
  let τ := fun z : ℂ => w+s*(z-xy a y)
  let l := fun t : ℝ => xy t y
  have ct : Continuous τ := by unfold τ; fun_prop
  have lc : Continuous l := by unfold l xy; fun_prop
  have im (t : ℝ) : (τ (l t)).im = w.im := by
    rcases sq_eq_one_iff.mp ss with h|h <;> simp [τ,l,xy,h]
  let O := D ∩ τ ⁻¹' R.D
  let W := connectedComponentIn O (l a)
  have oo : IsOpen O := op.inter (R.op.preimage ct)
  have wo : IsOpen W := oo.connectedComponentIn
  have sub : W ⊆ O := connectedComponentIn_subset _ _
  have init : τ (l a) = w := by simp [τ,l]
  have wa : l a ∈ W := mem_connectedComponentIn
    ⟨(seg a left_mem_uIcc).1,by change τ (l a) ∈ R.D; rw [init]; exact R.domain_sub hw⟩
  have nt : NaturalDevelopment q (τ ⁻¹' R.D) (R.f ∘ τ) := by
    have eq : τ = (fun z => s*(z-(xy a y-s*w))) := by
      funext z; dsimp [τ]; linear_combination -w*ss
    rw [eq]; exact R.nat.affine_precomp R.op ss
  have eq : EqOn f (R.f ∘ τ) W :=
    holomorphic_eqOn_of_eventuallyEq wo isPreconnected_connectedComponentIn
      (nd.hol.mono (sub.trans inter_subset_left)) (nt.hol.mono (sub.trans inter_subset_right)) wa ev
  let U := l ⁻¹' W ∩ (τ ∘ l) ⁻¹' flowBox R.T R.H
  have uo : IsOpen U := (wo.preimage lc).inter ((flowBox_open _ _).preimage (ct.comp lc))
  have au : a ∈ U := ⟨wa,by change τ (l a) ∈ flowBox R.T R.H; rwa [init]⟩
  have closed : closure U ∩ uIcc a b ⊆ U := by
    rintro t ⟨tu,ti⟩
    have rc : Continuous (fun t => (τ (l t)).re) := continuous_re.comp (ct.comp lc)
    have bd : (τ (l t)).re ∈ Icc 0 R.T :=
      closure_minimal (s := U) (t := (fun u => (τ (l u)).re) ⁻¹' Icc 0 R.T)
        (fun _ hu => Ioo_subset_Icc_self hu.2.1) (isClosed_Icc.preimage rc) tu
    have base : (τ (l t)).im ∈ R.base := by rw [R.interval,im]; exact hw.2
    have dom := R.domain _ base _ bd
    rw [show xy (τ (l t)).re (τ (l t)).im = τ (l t) from re_add_im _] at dom
    have mem : l t ∈ O := ⟨(seg t ti).1,dom⟩
    have wt : l t ∈ W := by
      have near := lc.continuousAt.eventually (oo.connectedComponentIn.eventually_mem
        (mem_connectedComponentIn mem))
      obtain ⟨r,hr,ru⟩ := mem_closure_iff_nhds.mp tu _ near
      have er := connectedComponentIn_eq (show l r ∈ connectedComponentIn O (l t) from hr)
      have eu := connectedComponentIn_eq (show l r ∈ connectedComponentIn O (l a) from ru.1)
      change l t ∈ connectedComponentIn O (l a)
      rw [eu,← er]
      exact mem_connectedComponentIn mem
    have miss : R.f (xy (τ (l t)).re (τ (l t)).im) ∉ J := by
      rw [show xy (τ (l t)).re (τ (l t)).im = τ (l t) from re_add_im _]
      exact fun h => (seg t ti).2 ((eq wt).symm ▸ h)
    have left : 0 < (τ (l t)).re := bd.1.lt_of_ne (fun e => miss (by rw [← e]; exact R.start _ base))
    have right : (τ (l t)).re < R.T := bd.2.lt_of_ne (fun e => miss (by rw [e]; exact R.back _ base))
    exact ⟨wt,⟨left,right⟩,by rw [Function.comp_apply,im]; exact hw.2⟩
  have ub := isPreconnected_uIcc.subset_of_closure_inter_subset uo
    ⟨a,left_mem_uIcc,au⟩ closed (show b ∈ uIcc a b from right_mem_uIcc)
  exact ⟨_,ub.2,(eq ub.1).symm⟩


variable {ι : Type} (R : ι → ReturnBox q J) {a b c d : ℝ}
  (op : IsOpen D) (nd : NaturalDevelopment q D f)
  (box : ∀ z ∈ transverseRect a b c d, z ∈ D ∧ f z ∉ J)

include op nd box in
theorem transfer_near {x y : ℂ} (hx : x ∈ transverseRect a b c d)
    (hy : y ∈ transverseRect a b c d) (im : x.im = y.im) :
    ∀ᶠ z in 𝓝 x, f z ∈ ⋃ i, (R i).region →
      f (z + (y-x)) ∈ ⋃ i, (R i).region := by
  have ct : Continuous (fun z : ℂ => z + (y-x)) := continuous_id.add continuous_const
  have atx : x+(y-x) ∈ transverseRect a b c d := by simpa using hy
  filter_upwards [(transverseRect_open _ _ _ _).eventually_mem hx,
    ct.continuousAt.eventually ((transverseRect_open _ _ _ _).eventually_mem atx)] with z hz hw h
  let w := z+(y-x)
  have wi : w.im = z.im := by simp [w,im]
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  have seg (t : ℝ) (ht : t ∈ uIcc z.re w.re) : xy t z.im ∈ D ∧ f (xy t z.im) ∉ J := by
    apply box
    change w ∈ transverseRect a b c d at hw
    have l := (lt_min hz.1 hw.1).trans_le ht.1
    have r := ht.2.trans_lt (max_lt hz.2.1 hw.2.1)
    simpa [xy,transverseRect] using And.intro l (And.intro r hz.2.2)
  have h' := (R i).plaque op nd seg (by rwa [show xy z.re z.im = z from re_add_im _])
  rwa [← wi,show xy w.re w.im = w from re_add_im _] at h'

include op nd box in
theorem closure_plaque {x y : ℂ} (hx : x ∈ transverseRect a b c d)
    (hy : y ∈ transverseRect a b c d) (im : x.im = y.im)
    (hit : f x ∈ closure (⋃ i, (R i).region)) :
    f y ∈ closure (⋃ i, (R i).region) := by
  apply mem_closure_iff_nhds.mpr
  intro U hu
  let τ := fun z : ℂ => z+(y-x)
  have tc : Tendsto τ (𝓝 x) (𝓝 y) := by
    have ct : Continuous τ := continuous_id.add continuous_const
    simpa [τ] using (ct.continuousAt (x := x)).tendsto
  have near := ((nd.hol.mdifferentiableAt (op.mem_nhds (box y hy).1)).continuousAt.tendsto.comp tc)
  have fr := mem_closure_iff_frequently.mp hit
  rw [← nd.map_nhds op (box x hx).1] at fr
  have fr' : ∃ᶠ z in 𝓝 x, f z ∈ ⋃ i, (R i).region := fr
  obtain ⟨z,hz,tz,uz⟩ := (fr'.and_eventually ((transfer_near R op nd box hx hy im).and
    (show ∀ᶠ z in 𝓝 x, f (τ z) ∈ U from near hu))).exists
  exact ⟨_,uz,tz hz⟩

include op nd box in
theorem frontier_plaque {x y : ℂ} (hx : x ∈ transverseRect a b c d)
    (hy : y ∈ transverseRect a b c d) (im : x.im = y.im)
    (hit : f x ∈ frontier (closure (⋃ i, (R i).region))) :
    f y ∈ frontier (closure (⋃ i, (R i).region)) := by
  rw [frontier,closure_closure] at hit ⊢
  refine ⟨closure_plaque R op nd box hx hy im hit.1,?_⟩
  intro inside
  apply hit.2
  rw [mem_interior_iff_mem_nhds,← nd.map_nhds op (box x hx).1,Filter.mem_map]
  let τ := fun z : ℂ => z+(y-x)
  have tc : Tendsto τ (𝓝 x) (𝓝 y) := by
    have ct : Continuous τ := continuous_id.add continuous_const
    simpa [τ] using (ct.continuousAt (x := x)).tendsto
  have near := ((nd.hol.mdifferentiableAt (op.mem_nhds (box y hy).1)).continuousAt.tendsto.comp tc)
  filter_upwards [(transverseRect_open _ _ _ _).eventually_mem hx,
    tc.eventually ((transverseRect_open _ _ _ _).eventually_mem hy),
    near (mem_interior_iff_mem_nhds.mp inside)] with z hz hw h
  exact closure_plaque R op nd box hw hz (by simp [τ,im]) h


omit [T2Space X] in
theorem gap_region_subset {B : Set ℝ} (sub : B ⊆ Icc 0 H)
    (o : IsOpen D) (n : NaturalDevelopment q D f)
    (times : ∀ i : CutGap B, ∃ T > 0, ∀ y ∈ i.interval, FirstReturn D f J y T)
    (i : CutGap B) : (gapBox o n times i).region ⊆ swept D f J H := by
  rintro _ ⟨z,hz,rfl⟩
  change z.re ∈ Ioo 0 (times i).choose ∧ z.im ∈ Ioo 0 (i.right-i.left) at hz
  have yi : z.im+i.left ∈ i.interval :=
    ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have ret := (times i).choose_spec.2 _ yi
  refine ⟨_,⟨(sub i.left_mem).1.trans_lt yi.1,yi.2.trans_le (sub i.right_mem).2⟩,
    z.re,hz.1.1,fun t ht => ret.2.1 t ⟨ht.1,ht.2.trans hz.1.2.le⟩,
    fun t ht => ret.2.2.2.2 t ⟨ht.1,ht.2.trans_lt hz.1.2⟩,?_⟩
  change f (xy z.re (z.im+i.left)) = f (z+(i.left:ℂ)*I)
  congr 1
  simp only [xy,ofReal_add,add_mul,← add_assoc,re_add_im]

def BoxCover (q : QuadraticDifferential P) (J W : Set X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (R : ι → ReturnBox q J),
    closure W = closure (⋃ i, (R i).region)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem BoxCover.union {U V : Set X} (hu : BoxCover q J U) (hv : BoxCover q J V) :
    BoxCover q J (U ∪ V) := by
  obtain ⟨I,fi,A,ha⟩ := hu
  obtain ⟨L,fl,B,hb⟩ := hv
  let R : I ⊕ L → ReturnBox q J := Sum.elim A B
  refine ⟨I ⊕ L,inferInstance,R,?_⟩
  have e : (⋃ i, (R i).region) = (⋃ i, (A i).region) ∪ ⋃ i, (B i).region := by
    ext p
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,h⟩; cases i with
      | inl i => exact Or.inl ⟨i,h⟩
      | inr i => exact Or.inr ⟨i,h⟩
    · rintro (⟨i,h⟩|⟨i,h⟩)
      · exact ⟨Sum.inl i,h⟩
      · exact ⟨Sum.inr i,h⟩
  rw [e,closure_union,closure_union,ha,hb]

include op nd box in
theorem BoxCover.frontier_horizontal {W : Set X} (cover : BoxCover q J W)
    {x y : ℂ} (hx : x ∈ transverseRect a b c d) (hy : y ∈ transverseRect a b c d)
    (im : x.im = y.im) (hit : f x ∈ frontier (closure W)) :
    f y ∈ frontier (closure W) := by
  obtain ⟨_,_,A,e⟩ := cover
  rw [e] at hit ⊢
  exact frontier_plaque A op nd box hx hy im hit

variable [MeasurableSpace X] [BorelSpace X] (C : StretchAtlas q h pos)
variable [CompactSpace X] [ConnectedSpace X] [IsFiniteMeasure C.sourceArea]
include C in
theorem swept_boxCover
    (a : q.area univ = 1) (A : Transversal (opposite q)) {H : ℝ} (hp : 0 < H)
    (bound : ∀ y ∈ Ioo 0 H, -y ∈ Ioo A.l A.r)
    (cl : IsClosed J)
    (start : ∀ y ∈ Ioo 0 H, horizontalDevelopment A (xy 0 y) ∈ J)
    (inj : InjOn (fun y => horizontalDevelopment A (xy 0 y)) (Ioo 0 H))
    (tr : ∀ y ∈ Ioo 0 H, ∀ᶠ z in 𝓝 (xy 0 y), horizontalDevelopment A z ∈ J ↔ z.re = 0)
    {V : Set X} (vf : V.Finite)
    (interior_hit : ∀ p ∈ J, p ∉ V → ∃ y ∈ Ioo 0 H, horizontalDevelopment A (xy 0 y) = p) :
    BoxCover q J (swept (horizontalDomain A) (horizontalDevelopment A) J H) := by
  obtain ⟨B,fb,l,r,s,t⟩ := finite_return_intervals C a A hp bound cl start inj tr vf interior_hit
  have o := horizontalDomain_open A
  have n := horizontalDevelopment_natural A
  let := CutGap.finite fb
  refine ⟨CutGap B,inferInstance,gapBox o n t,Subset.antisymm ?_ ?_⟩
  · rw [closure_iUnion_of_finite]
    exact swept_closure fb l r s o n t cl (fun y hy => (tr y hy).mono fun _ e => e.mp)
  · exact closure_mono (iUnion_subset (gap_region_subset s o n t))

end Teichmuller.Hubbard
