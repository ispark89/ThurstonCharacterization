/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.BandComparison
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
/-! # Regular transverse developments

Glue every rectangle of regular continuation through the horizontal core.
The resulting domain is open and vertically interval-shaped. A compact
injective vertical segment admits a positive-width embedded band.
No claim of global transversality or full-measure coverage is built in.
-/
open Complex Surface Surface.FiniteType Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}

omit [T2Space X] in
theorem analyticAt_chart_comp {D : Set ℂ} (op : IsOpen D)
    {f : ℂ → X} (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    {z : ℂ} (hz : z ∈ D) (e : Coordinate X) (he : f z ∈ e.val.source) :
    AnalyticAt ℂ (e.val ∘ f) z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have d := hol.mdifferentiableAt (op.mem_nhds hz)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [op.mem_nhds hz, d.continuousAt (e.val.open_source.mem_nhds he)] with w hw hew
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hew).comp w
      (hol.mdifferentiableAt (op.mem_nhds hw)))

/-- Identity theorem for holomorphic maps into a Hausdorff Riemann surface. -/
theorem holomorphic_eqOn_of_eventuallyEq {D : Set ℂ} (op : IsOpen D)
    (conn : IsPreconnected D) {f g : ℂ → X}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D)
    {a : ℂ} (ha : a ∈ D) (h : f =ᶠ[𝓝 a] g) : EqOn f g D := by
  let E := {z | f =ᶠ[𝓝 z] g}
  have eop : IsOpen E := isOpen_setOfPred_eventually_nhds
  have cl : closure E ∩ D ⊆ E := by
    intro z hz
    have cf := (hf.mdifferentiableAt (op.mem_nhds hz.2)).continuousAt
    have cg := (hg.mdifferentiableAt (op.mem_nhds hz.2)).continuousAt
    have eq : f z = g z := by
      let : NeBot (𝓝[E] z) := mem_closure_iff_nhdsWithin_neBot.mp hz.1
      exact tendsto_nhds_unique_of_eventuallyEq
        (cf.tendsto.mono_left nhdsWithin_le_nhds)
        (cg.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.mono (eventually_mem_nhdsWithin (s := E)) (fun w hw =>
          (show f =ᶠ[𝓝 w] g from hw).self_of_nhds))
    let e : Coordinate X := ⟨chartAt ℂ (f z),chart_mem_atlas _ _⟩
    have he : f z ∈ e.val.source := mem_chart_source _ _
    have ev : ∀ᶠ w in 𝓝 z, w ∈ D ∧ f w ∈ e.val.source ∧ g w ∈ e.val.source :=
      (show ∀ᶠ w in 𝓝 z, w ∈ D from op.mem_nhds hz.2).and ((show ∀ᶠ w in 𝓝 z, f w ∈ e.val.source from cf (e.val.open_source.mem_nhds he)).and
        (cg (e.val.open_source.mem_nhds (eq ▸ he))))
    obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp ev
    obtain ⟨w,hw,hwE⟩ := (mem_closure_iff_nhds.mp hz.1 _ (Metric.ball_mem_nhds z hr))
    have af : AnalyticOnNhd ℂ (e.val ∘ f) (Metric.ball z r) := fun u hu =>
      analyticAt_chart_comp op hf (ball hu).1 e (ball hu).2.1
    have ag : AnalyticOnNhd ℂ (e.val ∘ g) (Metric.ball z r) := fun u hu =>
      analyticAt_chart_comp op hg (ball hu).1 e (ball hu).2.2
    have heq : (e.val ∘ f) =ᶠ[𝓝 w] (e.val ∘ g) :=
      (show f =ᶠ[𝓝 w] g from hwE).mono (fun u hu => congrArg e.val hu)
    have eqOn := af.eqOn_of_preconnected_of_eventuallyEq ag
      (convex_ball z r).isPreconnected hw heq
    exact (show ∀ᶠ u in 𝓝 z, u ∈ Metric.ball z r from Metric.ball_mem_nhds z hr).mono fun u hu =>
      e.val.injOn (ball hu).2.1 (ball hu).2.2 (eqOn hu)
  have sub := conn.subset_of_closure_inter_subset eop ⟨a,ha,h⟩ cl
  exact fun z hz => (sub hz).self_of_nhds

/-- A regular local isometry from the natural coordinate plane: the
pullback of the quadratic differential is exactly dz². -/
structure NaturalDevelopment (q : QuadraticDifferential P) (D : Set ℂ) (f : ℂ → X) : Prop where
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D
  avoids : ∀ z ∈ D, f z ∉ P
  unit : ∀ z ∈ D, ∀ e : Coordinate X, f z ∈ e.val.source →
    q.coeff e (e.val (f z)) * deriv (e.val ∘ f) z ^ 2 = 1

def transverseRect (l r b t : ℝ) : Set ℂ :=
  {z | l < z.re ∧ z.re < r ∧ b < z.im ∧ z.im < t}

theorem transverseRect_open (l r b t : ℝ) : IsOpen (transverseRect l r b t) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const)))

theorem transverseRect_convex (l r b t : ℝ) :
    Convex ℝ (transverseRect l r b t) := by
  rintro z ⟨zl,zr,zb,zt⟩ w ⟨wl,wr,wb,wt⟩ a d ha hd had
  change l < (a • z + d • w).re ∧ (a • z + d • w).re < r ∧
    b < (a • z + d • w).im ∧ (a • z + d • w).im < t
  simp only [add_re,add_im,real_smul, mul_re, mul_im, ofReal_re,ofReal_im,
    zero_mul,sub_zero,add_zero]
  constructor
  · calc l = a*l + d*l := by rw [← add_mul,had,one_mul]
         _ < a*z.re + d*w.re := by
           rcases lt_or_eq_of_le ha with ha|ha
           · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left zl ha) (mul_le_mul_of_nonneg_left wl.le hd)
           · have hd' : 0 < d := by linarith
             exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left zl.le ha.le) (mul_lt_mul_of_pos_left wl hd')
  · constructor
    · calc a*z.re+d*w.re < a*r+d*r := by
             rcases lt_or_eq_of_le ha with ha|ha
             · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left zr ha) (mul_le_mul_of_nonneg_left wr.le hd)
             · have hd' : 0 < d := by linarith
               exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left zr.le ha.le) (mul_lt_mul_of_pos_left wr hd')
           _ = r := by rw [← add_mul,had,one_mul]
    · constructor
      · calc b = a*b+d*b := by rw [← add_mul,had,one_mul]
             _ < a*z.im+d*w.im := by
               rcases lt_or_eq_of_le ha with ha|ha
               · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left zb ha) (mul_le_mul_of_nonneg_left wb.le hd)
               · have hd' : 0 < d := by linarith
                 exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left zb.le ha.le) (mul_lt_mul_of_pos_left wb hd')
      · calc a*z.im+d*w.im < a*t+d*t := by
               rcases lt_or_eq_of_le ha with ha|ha
               · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left zt ha) (mul_le_mul_of_nonneg_left wt.le hd)
               · have hd' : 0 < d := by linarith
                 exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left zt.le ha.le) (mul_lt_mul_of_pos_left wt hd')
             _ = t := by rw [← add_mul,had,one_mul]

/-- A rectangular continuation across the original real axis. -/
structure TransverseRectangle (q : QuadraticDifferential P) (A : Cylinder P) where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ
  lr : l < r
  bottom : b < 0
  top : 0 < t
  f : ℂ → X
  natural : NaturalDevelopment q (transverseRect l r b t) f
  initial : EqOn f A.g (transverseRect l r b t ∩ strip A.h)

namespace TransverseRectangle
variable {q : QuadraticDifferential P} {A : Cylinder P}

def domain (R : TransverseRectangle q A) := transverseRect R.l R.r R.b R.t

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem open_domain (R : TransverseRectangle q A) : IsOpen R.domain :=
  transverseRect_open _ _ _ _

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem convex_domain (R : TransverseRectangle q A) : Convex ℝ R.domain :=
  transverseRect_convex _ _ _ _

theorem agree (R S : TransverseRectangle q A) : EqOn R.f S.f (R.domain ∩ S.domain) := by
  intro z hz
  let w : ℂ := (z.re : ℂ)
  have hwR : w ∈ R.domain := by
    rcases hz.1 with ⟨h1,h2,_,_⟩
    exact ⟨by simpa [w] using h1,by simpa [w] using h2,by simpa [w] using R.bottom,by simpa [w] using R.top⟩
  have hwS : w ∈ S.domain := by
    rcases hz.2 with ⟨h1,h2,_,_⟩
    exact ⟨by simpa [w] using h1,by simpa [w] using h2,by simpa [w] using S.bottom,by simpa [w] using S.top⟩
  have hs : w ∈ strip A.h := by simp [w,strip,A.hpos]
  have os : IsOpen (strip A.h) := isOpen_lt continuous_im.abs continuous_const
  have ev : R.f =ᶠ[𝓝 w] S.f := by
    filter_upwards [R.open_domain.mem_nhds hwR,S.open_domain.mem_nhds hwS,os.mem_nhds hs] with u huR huS hus
    exact (R.initial ⟨huR,hus⟩).trans (S.initial ⟨huS,hus⟩).symm
  exact holomorphic_eqOn_of_eventuallyEq (R.open_domain.inter S.open_domain)
    (R.convex_domain.inter S.convex_domain).isPreconnected
    (R.natural.hol.mono inter_subset_left) (S.natural.hol.mono inter_subset_right)
    ⟨hwR,hwS⟩ ev hz

end TransverseRectangle

variable (q : QuadraticDifferential P) (A : Cylinder P)

/-- The union of all genuine rectangular continuations, not a postulated
global developing map. -/
def transverseDomain : Set ℂ := ⋃ R : TransverseRectangle q A, R.domain

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem transverseDomain_open : IsOpen (transverseDomain q A) :=
  isOpen_iUnion fun R => R.open_domain

open Classical in
def transverseDevelopment (z : ℂ) : X :=
  if h : ∃ R : TransverseRectangle q A, z ∈ R.domain then h.choose.f z else A.g z

theorem transverseDevelopment_eq (R : TransverseRectangle q A) :
    EqOn (transverseDevelopment q A) R.f R.domain := by
  intro z hz
  unfold transverseDevelopment
  have h : ∃ S : TransverseRectangle q A, z ∈ S.domain := ⟨R,hz⟩
  rw [dite_eq_left h]
  exact h.choose.agree R ⟨h.choose_spec,hz⟩

theorem transverseDevelopment_natural :
    NaturalDevelopment q (transverseDomain q A) (transverseDevelopment q A) := by
  have local_eq (z : ℂ) (hz : z ∈ transverseDomain q A) :
      ∃ R : TransverseRectangle q A, z ∈ R.domain ∧
        transverseDevelopment q A =ᶠ[𝓝 z] R.f := by
    obtain ⟨R,hR⟩ := mem_iUnion.mp hz
    exact ⟨R,hR,(show ∀ᶠ w in 𝓝 z, w ∈ R.domain from R.open_domain.mem_nhds hR).mono
      (fun w hw => transverseDevelopment_eq q A R hw)⟩
  constructor
  · intro z hz
    obtain ⟨R,hR,ev⟩ := local_eq z hz
    exact ((R.natural.hol.mdifferentiableAt (R.open_domain.mem_nhds hR)).congr_of_eventuallyEq ev).mdifferentiableWithinAt
  · intro z hz
    obtain ⟨R,hR,ev⟩ := local_eq z hz
    rw [ev.eq_of_nhds]
    exact R.natural.avoids z hR
  · intro z hz e he
    obtain ⟨R,hR,ev⟩ := local_eq z hz
    have d : (e.val ∘ transverseDevelopment q A) =ᶠ[𝓝 z] (e.val ∘ R.f) :=
      ev.mono (fun w hw => congrArg e.val hw)
    rw [ev.eq_of_nhds,d.deriv_eq]
    exact R.natural.unit z hR e (ev.eq_of_nhds ▸ he)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- The whole initial strip is contained in the maximal continuation. -/
theorem strip_subset_transverseDomain (hA : q.horizontal A) :
    strip A.h ⊆ transverseDomain q A := by
  intro z hz
  let R : TransverseRectangle q A :=
    { l := z.re - 1
      r := z.re + 1
      b := -(A.h / 2)
      t := A.h / 2
      lr := by linarith
      bottom := by linarith [A.hpos]
      top := by linarith [A.hpos]
      f := A.g
      natural := by
        have sub : transverseRect (z.re-1) (z.re+1) (-(A.h/2)) (A.h/2) ⊆ strip A.h :=
          fun w hw => abs_lt.mpr ⟨hw.2.2.1,hw.2.2.2⟩
        exact ⟨A.hol.mono sub,fun w hw => A.avoids w (sub hw),fun w hw => hA w (sub hw)⟩
      initial := fun _ _ => rfl }
  exact mem_iUnion.mpr ⟨R,by
    have him := abs_lt.mp (show |z.im| < A.h/2 from hz)
    exact ⟨by dsimp [R]; linarith,by dsimp [R]; linarith,him.1,him.2⟩⟩

/-- Any point of the initial strip continues with the given parametrization. -/
theorem transverseDevelopment_initial (hA : q.horizontal A) :
    EqOn (transverseDevelopment q A) A.g (strip A.h) := by
  intro z hz
  obtain ⟨R,hR⟩ := mem_iUnion.mp (strip_subset_transverseDomain q A hA hz)
  exact (transverseDevelopment_eq q A R hR).trans (R.initial ⟨hR,hz⟩)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- Vertical continuation has no gaps between the core and a point reached
by a rectangular continuation. -/
theorem transverseDomain_vertical {z : ℂ} (hz : z ∈ transverseDomain q A)
    {s : ℝ} (hs : s ∈ uIcc 0 z.im) :
    ((z.re : ℂ) + (s : ℂ)*I) ∈ transverseDomain q A := by
  obtain ⟨R,hR⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨R,?_⟩
  rcases hR with ⟨hl,hr,hb,ht⟩
  simp only [uIcc,mem_Icc] at hs
  change R.l < (_ : ℂ).re ∧ (_ : ℂ).re < R.r ∧
    R.b < (_ : ℂ).im ∧ (_ : ℂ).im < R.t
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  exact ⟨hl,hr,(lt_min R.bottom hb).trans_le hs.1,hs.2.trans_lt (max_lt R.top ht)⟩

omit [T2Space X] in
/-- A unit developing map is locally injective, by the analytic inverse
function theorem. -/
theorem NaturalDevelopment.locally_injective {D : Set ℂ} {f : ℂ → X}
    (nat : NaturalDevelopment q D f) (op : IsOpen D) {z : ℂ} (hz : z ∈ D) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ D ∧ InjOn f U := by
  let e : Coordinate X := ⟨chartAt ℂ (f z),chart_mem_atlas _ _⟩
  have he : f z ∈ e.val.source := mem_chart_source _ _
  have an := analyticAt_chart_comp op nat.hol hz e he
  have nz : deriv (e.val ∘ f) z ≠ 0 := by
    intro hn
    have h := nat.unit z hz e he
    rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
    exact zero_ne_one h
  have d := an.hasStrictDerivAt
  have ev := d.eventually_left_inverse nz
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (ev.and (show ∀ᶠ w in 𝓝 z, w ∈ D from op.mem_nhds hz))
  refine ⟨Metric.ball z r,Metric.isOpen_ball,Metric.mem_ball_self hr,
    fun w hw => (hball hw).2,?_⟩
  intro u hu v hv eq
  have hu' := (hball hu).1
  have hv' := (hball hv).1
  exact hu'.symm.trans ((congrArg (fun x => HasStrictDerivAt.localInverse _ _ _ d nz (e.val x)) eq).trans hv')

/-- Uniform thickening of an injective compact set for a continuous
locally injective map into a Hausdorff space. -/
theorem compact_injective_thickening {M Y : Type*} [MetricSpace M]
    [TopologicalSpace Y] [T2Space Y] {D K : Set M} {f : M → Y}
    (op : IsOpen D) (kc : IsCompact K) (kd : K ⊆ D)
    (ct : ContinuousOn f D) (inj : InjOn f K)
    (loc : ∀ z ∈ D, ∃ U : Set M, IsOpen U ∧ z ∈ U ∧ U ⊆ D ∧ InjOn f U) :
    ∃ δ > 0, Metric.thickening δ K ⊆ D ∧ InjOn f (Metric.thickening δ K) := by
  let O : Set (M × M) := {p | p.1 ∈ D ∧ p.2 ∈ D ∧ f p.1 ≠ f p.2}
  have oopen : IsOpen O := by
    have ct' : ContinuousOn (fun p : M × M => (f p.1, f p.2)) (D ×ˢ D) :=
      (ct.comp continuous_fst.continuousOn (fun p hp => (show p ∈ D ×ˢ D from hp).1)).prodMk
        (ct.comp continuous_snd.continuousOn (fun p hp => (show p ∈ D ×ˢ D from hp).2))
    have oo : IsOpen (D ×ˢ D : Set (M × M)) := op.prod op
    have opN : IsOpen {p : Y × Y | p.1 ≠ p.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl
    convert ct'.isOpen_inter_preimage oo opN using 1
    ext p
    simp only [O,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_preimage]
    tauto
  let V : Set (M × M) := ⋃ (U : Set M) (_ : IsOpen U ∧ U ⊆ D ∧ InjOn f U), U ×ˢ U
  have vopen : IsOpen V := isOpen_iUnion fun U => isOpen_iUnion fun h => h.1.prod h.1
  have sub : K ×ˢ K ⊆ O ∪ V := by
    intro p hp
    by_cases e : f p.1 = f p.2
    · have ep := inj hp.1 hp.2 e
      obtain ⟨U,uo,mem,ud,ui⟩ := loc p.1 (kd hp.1)
      exact Or.inr (mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨⟨uo,ud,ui⟩,mem,ep ▸ mem⟩⟩)
    · exact Or.inl ⟨kd hp.1,kd hp.2,e⟩
  obtain ⟨r,hr,rs⟩ := (kc.prod kc).exists_thickening_subset_open (oopen.union vopen) sub
  obtain ⟨s,hs,ss⟩ := kc.exists_thickening_subset_open op kd
  refine ⟨min r s,lt_min hr hs,?_,?_⟩
  · exact (Metric.thickening_mono (min_le_right r s) K).trans ss
  · intro u hu v hv eq
    obtain ⟨x,hx,hux⟩ := Metric.mem_thickening_iff.mp hu
    obtain ⟨y,hy,hvy⟩ := Metric.mem_thickening_iff.mp hv
    have hp : (u,v) ∈ Metric.thickening r (K ×ˢ K) := by
      refine Metric.mem_thickening_iff.mpr ⟨(x,y),⟨hx,hy⟩,?_⟩
      rw [Prod.dist_eq]
      exact max_lt (hux.trans_le (min_le_left r s)) (hvy.trans_le (min_le_left r s))
    rcases rs hp with hO|hV
    · exact (hO.2.2 eq).elim
    · obtain ⟨U,hU⟩ := mem_iUnion.mp hV
      obtain ⟨info,hm⟩ := mem_iUnion.mp hU
      exact info.2.2 hm.1 hm.2 eq

/-- A regular injective compact vertical orbit segment has an embedded
positive-width rectangular neighborhood. It includes both endpoints.
This supplies actual bands, not a postulated family of crossings. -/
theorem transverse_band_of_segment {x a b : ℝ} (ab : a ≤ b)
    (seg : (fun s : ℝ => (x : ℂ) + (s : ℂ)*I) '' Icc a b ⊆ transverseDomain q A)
    (inj : InjOn (transverseDevelopment q A)
      ((fun s : ℝ => (x : ℂ) + (s : ℂ)*I) '' Icc a b)) :
    ∃ δ > 0, let B := transverseRect (x-δ) (x+δ) (a-δ) (b+δ)
      B ⊆ transverseDomain q A ∧ InjOn (transverseDevelopment q A) B ∧
      NaturalDevelopment q B (transverseDevelopment q A) := by
  let K := (fun s : ℝ => (x : ℂ) + (s : ℂ)*I) '' Icc a b
  have kc : IsCompact K := isCompact_Icc.image (continuous_const.add (continuous_ofReal.mul continuous_const))
  have op := transverseDomain_open q A
  have nd := transverseDevelopment_natural q A
  obtain ⟨δ,hδ,sub,ii⟩ := compact_injective_thickening op kc seg nd.hol.continuousOn inj
    (fun _ hz => nd.locally_injective q op hz)
  have inc : transverseRect (x-δ/3) (x+δ/3) (a-δ/3) (b+δ/3) ⊆ Metric.thickening δ K := by
    intro z hz
    let s := max a (min b z.im)
    have smem : s ∈ Icc a b := ⟨le_max_left _ _,max_le ab (min_le_left _ _)⟩
    refine Metric.mem_thickening_iff.mpr ⟨(x : ℂ) + (s : ℂ)*I,⟨s,smem,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have re : |(z - ((x : ℂ) + (s : ℂ)*I)).re| < δ/3 := by
      rcases hz with ⟨h1,h2,_,_⟩
      simp [sub_re,add_re,mul_re]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have im : |(z - ((x : ℂ) + (s : ℂ)*I)).im| < δ/3 := by
      rcases hz with ⟨_,_,h1,h2⟩
      simp [sub_im,add_im,mul_im]
      apply abs_lt.mpr
      dsimp [s]
      constructor
      · rcases le_total b z.im with h|h
        · rw [min_eq_left h,max_eq_right ab]; linarith
        · rw [min_eq_right h]
          rcases le_total a z.im with h'|h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
      · rcases le_total b z.im with h|h
        · rw [min_eq_left h,max_eq_right ab]; linarith
        · rw [min_eq_right h]
          rcases le_total a z.im with h'|h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  refine ⟨δ/3,by positivity,inc.trans sub,ii.mono inc,?_⟩
  exact ⟨nd.hol.mono (inc.trans sub),fun z hz => nd.avoids z (sub (inc hz)),
    fun z hz => nd.unit z (sub (inc hz))⟩

end RiemannSurface.Flat
