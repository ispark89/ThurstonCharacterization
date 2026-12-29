/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FiniteEndpoint
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
open Complex Set Filter Topology MeasureTheory Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P}

omit [T2Space X] in
/-- A local natural coordinate at a regular point, together with its
inverse development. -/
theorem regular_local_development {p : X} (reg : p ∉ singularSet q) :
    ∃ (U : Set X) (V : Set ℂ) (φ : X → ℂ) (g : ℂ → X),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ 0 ∈ V ∧ φ p = 0 ∧ g 0 = p ∧
      MapsTo φ U V ∧ MapsTo g V U ∧ LeftInvOn g φ U ∧
      RightInvOn g φ V ∧ ContinuousOn φ U ∧ NaturalDevelopment q V g ∧
      (∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
        ∀ z ∈ D, f z ∈ U → AnalyticAt ℂ (φ ∘ f) z ∧
          (deriv (φ ∘ f) z)^2 = 1) := by
  let e : Coordinate X := ⟨chartAt ℂ p,chart_mem_atlas _ _⟩
  have ep : p ∈ e.val.source := mem_chart_source _ _
  have et := e.val.map_source ep
  have np : p ∉ P := fun h => reg (Or.inl h)
  have nq : q.coeff e (e.val p) ≠ 0 := fun h => reg (Or.inr ⟨np,h⟩)
  have aq := q.analytic e (e.val p) et (by rwa [e.val.left_inv ep])
  obtain ⟨F,aF,F0,dn,eq⟩ := regular_development aq nq
  let d := aF.hasStrictDerivAt.hasStrictFDerivAt_equiv dn
  let o := d.toOpenPartialHomeomorph F
  have os : e.val p ∈ o.source := d.mem_toOpenPartialHomeomorph_source
  have ot := o.map_source os
  have ev : ∀ᶠ w in 𝓝 (e.val p), w ∈ o.source ∧ w ∈ e.val.target ∧
      AnalyticAt ℂ F w ∧ deriv F w ≠ 0 ∧ (deriv F w)^2 = q.coeff e w :=
    (show ∀ᶠ w in 𝓝 (e.val p), w ∈ o.source from o.open_source.mem_nhds os).and ((show ∀ᶠ w in 𝓝 (e.val p), w ∈ e.val.target from e.val.open_target.mem_nhds et).and
      (aF.eventually_analyticAt.and ((aF.deriv.continuousAt.eventually_ne dn).and eq)))
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp ev
  let S := Metric.ball (e.val p) r
  let U := e.val.source ∩ e.val ⁻¹' S
  let V := o.target ∩ o.symm ⁻¹' S
  let φ := F ∘ e.val
  let g := e.val.symm ∘ o.symm
  have uo : IsOpen U := e.val.continuousOn.isOpen_inter_preimage e.val.open_source Metric.isOpen_ball
  have vo : IsOpen V := o.symm.continuousOn.isOpen_inter_preimage o.open_target Metric.isOpen_ball
  have pu : p ∈ U := ⟨ep,Metric.mem_ball_self hr⟩
  have ov (z : ℂ) (hz : z ∈ V) : o.symm z ∈ S := hz.2
  have egs (z : ℂ) (hz : z ∈ V) : g z ∈ e.val.source := e.val.map_target (ball (ov z hz)).2.1
  have eg (z : ℂ) (hz : z ∈ V) : e.val (g z) = o.symm z := e.val.right_inv (ball (ov z hz)).2.1
  have gu : MapsTo g V U := fun z hz => ⟨egs z hz,by change e.val (g z) ∈ S; rw [eg z hz]; exact hz.2⟩
  have f0 : φ p = 0 := F0
  have oi : o.symm 0 = e.val p := by
    rw [← F0]
    exact o.left_inv os
  have v0 : 0 ∈ V := ⟨by rw [← F0]; exact ot,
    by change o.symm 0 ∈ S; rw [oi]; exact Metric.mem_ball_self hr⟩
  have gp : g 0 = p := by change e.val.symm (o.symm 0) = p; rw [oi,e.val.left_inv ep]
  have phiv : MapsTo φ U V := by
    intro y hy
    have s := (ball hy.2).1
    exact ⟨o.map_source s,by change o.symm (o (e.val y)) ∈ S; rw [o.left_inv s]; exact hy.2⟩
  have li : LeftInvOn g φ U := by
    intro y hy
    change e.val.symm (o.symm (o (e.val y))) = y
    rw [o.left_inv (ball hy.2).1,e.val.left_inv hy.1]
  have ri : RightInvOn g φ V := by
    intro z hz
    change o (e.val (g z)) = z
    rw [eg z hz,o.right_inv hz.1]
  have dc (z : ℂ) (hz : z ∈ V) :
      HasDerivAt o.symm ((deriv F (o.symm z))⁻¹) z :=
    o.hasDerivAt_symm hz.1 (ball hz.2).2.2.2.1
      ((ball hz.2).2.2.1.differentiableAt.hasDerivAt)
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have dg (z : ℂ) (hz : z ∈ V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z :=
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (ball hz.2).2.1).comp z
      (dc z hz).differentiableAt.mdifferentiableAt
  have av (z : ℂ) (hz : z ∈ V) : g z ∉ P := by
    intro h
    have zz := q.zero_off e (o.symm z) (Or.inr h)
    exact (pow_ne_zero 2 (ball hz.2).2.2.2.1) ((ball hz.2).2.2.2.2.trans zz)
  have unit (z : ℂ) (hz : z ∈ V) (a : Coordinate X) (ha : g z ∈ a.val.source) :
      q.coeff a (a.val (g z)) * deriv (a.val ∘ g) z ^ 2 = 1 := by
    have da : DifferentiableAt ℂ (a.val ∘ e.val.symm) (o.symm z) :=
      mdifferentiableAt_iff_differentiableAt.mp
        ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) a.property ha).comp (o.symm z)
          (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (ball hz.2).2.1))
    have ch := (da.hasDerivAt.comp z (dc z hz)).deriv
    change deriv (a.val ∘ g) z = _ at ch
    rw [ch,mul_pow,← mul_assoc]
    have tr := q.overlap e a (g z) (egs z hz) ha (av z hz)
    rw [eg z hz] at tr
    rw [← tr,← (ball hz.2).2.2.2.2,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 (ball hz.2).2.2.2.1)]
  refine ⟨U,V,φ,g,uo,vo,pu,v0,f0,gp,phiv,gu,li,ri,?_,⟨fun z hz => (dg z hz).mdifferentiableWithinAt,av,unit⟩,?_⟩
  · have cF : ContinuousOn F S := fun z hz => (ball hz).2.2.1.continuousAt.continuousWithinAt
    exact cF.comp
      (e.val.continuousOn.mono inter_subset_left) (fun y hy => hy.2)
  · intro D f op nat z hz h
    have c := analyticAt_chart_comp op nat.hol hz e h.1
    have a : AnalyticAt ℂ (φ ∘ f) z := (ball h.2).2.2.1.comp (f := e.val ∘ f) c
    have ch := ((ball h.2).2.2.1.differentiableAt.hasDerivAt.comp z c.differentiableAt.hasDerivAt).deriv
    change deriv (φ ∘ f) z = _ at ch
    exact ⟨a,by rw [ch,mul_pow,(ball h.2).2.2.2.2]; exact nat.unit z hz e h.1⟩

omit [T2Space X] in
/-- Unit developments are preserved by translations and sign changes. -/
theorem NaturalDevelopment.affine_precomp {V : Set ℂ} {g : ℂ → X}
    (ng : NaturalDevelopment q V g) (vo : IsOpen V) {s c : ℂ} (sq : s^2 = 1) :
    NaturalDevelopment q ((fun z => s*(z-c)) ⁻¹' V) (g ∘ fun z => s*(z-c)) := by
  have derivA (z : ℂ) : HasDerivAt (fun z => s*(z-c)) s z := by
    simpa using (((hasDerivAt_id' z).sub_const c).const_mul s)
  have hol (z : ℂ) (hz : s*(z-c) ∈ V) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ fun z => s*(z-c)) z :=
    (ng.hol.mdifferentiableAt (vo.mem_nhds hz)).comp z
      (derivA z).differentiableAt.mdifferentiableAt
  refine ⟨fun z hz => (hol z hz).mdifferentiableWithinAt,fun z hz => ng.avoids _ hz,?_⟩
  intro z hz e he
  have an := analyticAt_chart_comp vo ng.hol hz e he
  have ch := (an.differentiableAt.hasDerivAt.comp z (derivA z)).deriv
  change deriv (e.val ∘ (g ∘ fun z => s*(z-c))) z = _ at ch
  rw [ch,mul_pow,sq,mul_one]
  exact ng.unit _ hz e he

open Classical in
omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- Glue agreeing unit developments on open sets. -/
theorem NaturalDevelopment.glue {D E : Set ℂ} {f g : ℂ → X}
    (nf : NaturalDevelopment q D f) (ng : NaturalDevelopment q E g)
    (od : IsOpen D) (oe : IsOpen E) (ag : EqOn f g (D ∩ E)) :
    NaturalDevelopment q (D ∪ E) (fun z => if z ∈ D then f z else g z) := by
  classical
  let h := fun z => if z ∈ D then f z else g z
  have localD (z : ℂ) (hz : z ∈ D) : h =ᶠ[𝓝 z] f :=
    (show ∀ᶠ w in 𝓝 z, w ∈ D from od.mem_nhds hz).mono fun w hw => ite_eq_left hw
  have localE (z : ℂ) (hz : z ∈ E) : h =ᶠ[𝓝 z] g := by
    filter_upwards [oe.mem_nhds hz] with w hw
    by_cases wd : w ∈ D
    · exact (ite_eq_left wd).trans (ag ⟨wd,hw⟩)
    · exact ite_eq_right wd
  have aux : ∀ z ∈ D ∪ E, ∃ (F : ℂ → X) (S : Set ℂ), IsOpen S ∧ z ∈ S ∧
      NaturalDevelopment q S F ∧ h =ᶠ[𝓝 z] F := by
    intro z hz
    rcases hz with hz|hz
    · exact ⟨f,D,od,hz,nf,localD z hz⟩
    · exact ⟨g,E,oe,hz,ng,localE z hz⟩
  change NaturalDevelopment q (D ∪ E) h
  constructor
  · intro z hz
    obtain ⟨F,S,op,mem,nd,eq⟩ := aux z hz
    exact ((nd.hol.mdifferentiableAt (op.mem_nhds mem)).congr_of_eventuallyEq eq).mdifferentiableWithinAt
  · intro z hz
    obtain ⟨F,S,op,mem,nd,eq⟩ := aux z hz
    rw [eq.eq_of_nhds]
    exact nd.avoids z mem
  · intro z hz e he
    obtain ⟨F,S,op,mem,nd,eq⟩ := aux z hz
    have d : (e.val ∘ h) =ᶠ[𝓝 z] (e.val ∘ F) := eq.mono (fun w hw => congrArg e.val hw)
    rw [eq.eq_of_nhds,d.deriv_eq]
    exact nd.unit z mem e (eq.eq_of_nhds ▸ he)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- Restriction preserves the natural-development identities. -/
theorem NaturalDevelopment.mono {D E : Set ℂ} {f : ℂ → X}
    (nd : NaturalDevelopment q D f) (sub : E ⊆ D) : NaturalDevelopment q E f :=
  ⟨nd.hol.mono sub,fun z hz => nd.avoids z (sub hz),fun z hz => nd.unit z (sub hz)⟩

/-- Analytic maps with unit squared derivative have a constant sign
on a vertical interval. -/
theorem vertical_terminal_affine {w : ℂ → ℂ} {x a T : ℝ} (at' : a < T)
    (an : ∀ t ∈ Ioo a T, AnalyticAt ℂ w ((x:ℂ)+(t:ℂ)*I))
    (unit : ∀ t ∈ Ioo a T, (deriv w ((x:ℂ)+(t:ℂ)*I))^2 = 1)
    (lim : Tendsto (fun t : ℝ => w ((x:ℂ)+(t:ℂ)*I)) (𝓝[<] T) (𝓝 0)) :
    ∃ s : ℂ, s^2 = 1 ∧ (∀ t ∈ Ioo a T, deriv w ((x:ℂ)+(t:ℂ)*I) = s) ∧
      ∀ t ∈ Ioo a T, w ((x:ℂ)+(t:ℂ)*I) = s*((x:ℂ)+(t:ℂ)*I-((x:ℂ)+(T:ℂ)*I)) := by
  let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*I
  let S : Set ℂ := {1,-1}
  have cz : Continuous z := continuous_const.add (continuous_ofReal.mul continuous_const)
  have disc : IsDiscrete S := (Set.finite_singleton (-1:ℂ)).insert 1 |>.isDiscrete
  have m : MapsTo (deriv w ∘ z) (Ioo a T) S := by
    intro t ht
    simpa [S,z] using (sq_eq_one_iff.mp (unit t ht))
  obtain ⟨s,hs,ds⟩ := (convex_Ioo a T).isPreconnected.eqOn_const_of_mapsTo disc
    (fun t ht => (show ContinuousAt (deriv w) (z t) from (an t ht).deriv.continuousAt).comp (f := z) cz.continuousAt |>.continuousWithinAt)
    m (show S.Nonempty from ⟨1,by simp [S]⟩)
  have sq : s^2 = 1 := sq_eq_one_iff.mpr (by simpa [S] using hs)
  have ds' (t : ℝ) (ht : t ∈ Ioo a T) : deriv w (z t) = s := ds ht
  let h := fun t : ℝ => w (z t) - s*(z t-z T)
  have hd (t : ℝ) (ht : t ∈ Ioo a T) : HasDerivAt h 0 t := by
    have d : HasDerivAt (fun u : ℝ => w (z u)) (s*I) t := by
      have dd := (an t ht).differentiableAt.hasDerivAt.comp (t:ℂ)
        (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (x:ℂ))
      simpa [z,Function.comp_def,ds' t ht] using dd.comp_ofReal
    have d' : HasDerivAt (fun u : ℝ => s*(z u-z T)) (s*I) t := by
      have dd := (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (x:ℂ)).sub_const (z T)
      simpa [z,Function.comp_def] using (dd.const_mul s).comp_ofReal
    simpa [h] using d.fun_sub d'
  let m := (a+T)/2
  have hm : m ∈ Ioo a T := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have same (t : ℝ) (ht : t ∈ Ioo a T) : h t = h m :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a T).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht hm
  have lim' : Tendsto h (𝓝[<] T) (𝓝 0) := by
    have ct : Continuous (fun u : ℝ => s*(z u-z T)) := continuous_const.mul (cz.sub continuous_const)
    have l : Tendsto (fun u : ℝ => s*(z u-z T)) (𝓝[<] T) (𝓝 0) := by
      have hh := ct.continuousAt.continuousWithinAt (x := T) (s := Iio T)
      change Tendsto _ _ (𝓝 (s*(z T-z T))) at hh
      simpa using hh
    simpa [h] using lim.sub l
  have hm0 : h m = 0 := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds lim'
    ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T from Ioo_mem_nhdsLT at').mono (fun t ht => (same t ht).symm))
  exact ⟨s,sq,ds',fun t ht => sub_eq_zero.mp ((same t ht).trans hm0)⟩

/-- At a regular endpoint, a maximal rectangular development can be
continued. In particular, finite termination cannot occur there. -/
theorem transverseDomain_contains_regular_limit (A : Cylinder P) {x T : ℝ}
    (hT : 0 < T)
    (seg : ∀ t ∈ Ioo 0 T, (x:ℂ)+(t:ℂ)*I ∈ transverseDomain q A)
    {p : X} (lim : Tendsto (fun t : ℝ => transverseDevelopment q A ((x:ℂ)+(t:ℂ)*I))
      (𝓝[<] T) (𝓝 p)) (reg : p ∉ singularSet q) :
    (x:ℂ)+(T:ℂ)*I ∈ transverseDomain q A := by
  classical
  let D := transverseDomain q A
  let f := transverseDevelopment q A
  let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*I
  have op : IsOpen D := transverseDomain_open q A
  have nd : NaturalDevelopment q D f := transverseDevelopment_natural q A
  obtain ⟨U,V,φ,g,uo,vo,pu,v0,f0,g0,phiv,gu,li,ri,cφ,ng,loc⟩ := regular_local_development reg
  have limU : ∀ᶠ t in 𝓝[<] T, f (z t) ∈ U := lim (uo.mem_nhds pu)
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp limU)
  let a := max 0 (T-r/2)
  have aT : a < T := max_lt hT (by linarith)
  have a0 : 0 ≤ a := le_max_left _ _
  have tail (t : ℝ) (ht : t ∈ Ioo a T) : z t ∈ D ∧ f (z t) ∈ U := by
    refine ⟨seg t ⟨a0.trans_lt ht.1,ht.2⟩,ball ?_ ht.2⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    have := (le_max_right (0:ℝ) (T-r/2)).trans_lt ht.1
    linarith
  let w := φ ∘ f
  have l0 : Tendsto (fun t : ℝ => w (z t)) (𝓝[<] T) (𝓝 0) := by
    have ct := cφ.continuousAt (uo.mem_nhds pu)
    simpa [w,f0,Function.comp_def] using ct.tendsto.comp lim
  obtain ⟨s,ss,sd,same⟩ := vertical_terminal_affine aT
    (fun t ht => (loc op nd _ (tail t ht).1 (tail t ht).2).1)
    (fun t ht => (loc op nd _ (tail t ht).1 (tail t ht).2).2) l0
  let τ := fun u : ℂ => s*(u-z T)
  let G := g ∘ τ
  have τc : Continuous τ := continuous_const.mul (continuous_id.sub continuous_const)
  have τ0 : τ (z T) = 0 := by simp [τ]
  have openW : IsOpen (τ ⁻¹' V) := vo.preimage τc
  obtain ⟨ε,hε,ballε⟩ := Metric.isOpen_iff.mp openW (z T) (by simpa [τ0] using v0)
  let δ := min (ε/4) ((T-a)/4)
  have δp : 0 < δ := lt_min (by linarith) (by linarith)
  have δε : δ ≤ ε/4 := min_le_left _ _
  have δa : δ ≤ (T-a)/4 := min_le_right _ _
  let B := transverseRect (x-δ) (x+δ) (T-δ) (T+δ)
  have Bop : IsOpen B := transverseRect_open _ _ _ _
  have Bsub : B ⊆ τ ⁻¹' V := by
    intro u hu
    apply ballε
    rw [Metric.mem_ball,dist_eq_norm]
    have norm := Complex.norm_le_abs_re_add_abs_im (u-z T)
    rcases hu with ⟨hl,hr,hb,ht⟩
    have re' : |(u-z T).re| < δ := by
      simp only [z,sub_re,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have im' : |(u-z T).im| < δ := by
      simp only [z,sub_im,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,zero_add,add_zero]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith
  have nG : NaturalDevelopment q B G := (ng.affine_precomp vo ss).mono Bsub
  let m := T-δ/2
  have ma : m ∈ Ioo a T := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have mb : z m ∈ B := by
    change x-δ < (z m).re ∧ (z m).re < x+δ ∧ T-δ < (z m).im ∧ (z m).im < T+δ
    simp [z,m]; constructor <;> linarith
  obtain ⟨R,memR⟩ := mem_iUnion.mp (tail m ma).1
  have fr : EqOn f R.f R.domain := transverseDevelopment_eq q A R
  have rmU : R.f (z m) ∈ U := by rw [← fr memR]; exact (tail m ma).2
  have wm : w (z m) = τ (z m) := same m ma
  have wdm : deriv w (z m) = s := sd m ma
  have near : ∀ᶠ u in 𝓝 (z m), u ∈ R.domain ∧ u ∈ B ∧ f u ∈ U := by
    have cf := (nd.hol.mdifferentiableAt (op.mem_nhds (tail m ma).1)).continuousAt
    exact (show ∀ᶠ u in 𝓝 (z m), u ∈ R.domain from R.open_domain.mem_nhds memR).and
      ((show ∀ᶠ u in 𝓝 (z m), u ∈ B from Bop.mem_nhds mb).and
        (cf (uo.mem_nhds (tail m ma).2)))
  have ans := (loc op nd _ (tail m ma).1 (tail m ma).2).1
  have sn : s ≠ -s := by
    intro e
    have hs : s = 0 := by linear_combination e / 2
    simp [hs] at ss
  have dnear : ∀ᶠ u in 𝓝 (z m), deriv w u ≠ -s :=
    ans.deriv.continuousAt.eventually_ne (by rwa [wdm])
  obtain ⟨b,hb,bb⟩ := Metric.eventually_nhds_iff.mp (near.and dnear)
  have bmem : z m ∈ Metric.ball (z m) b := Metric.mem_ball_self hb
  have bEq : EqOn w τ (Metric.ball (z m) b) := by
    apply Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
    · intro u hu
      exact (loc op nd u (mem_iUnion.mpr ⟨R,(bb hu).1.1⟩) (bb hu).1.2.2).1.differentiableAt.differentiableWithinAt
    · intro u hu
      exact (((hasDerivAt_id' u).sub_const (z T)).const_mul s).differentiableAt.differentiableWithinAt
    · intro u hu
      have d := (loc op nd u (mem_iUnion.mpr ⟨R,(bb hu).1.1⟩) (bb hu).1.2.2).2
      have eq := (sq_eq_sq_iff_eq_or_eq_neg.mp (d.trans ss.symm)).resolve_right (bb hu).2
      have dτ : deriv τ u = s := by
        simp [τ]
      exact eq.trans dτ.symm
    · exact bmem
    · exact wm
  have ev : R.f =ᶠ[𝓝 (z m)] G := by
    filter_upwards [Metric.ball_mem_nhds (z m) hb] with u hu
    have h := bb hu
    calc R.f u = f u := (fr h.1.1).symm
         _ = g (φ (f u)) := (li h.1.2.2).symm
         _ = G u := congrArg g (bEq hu)
  have agree : EqOn R.f G (R.domain ∩ B) :=
    holomorphic_eqOn_of_eventuallyEq (R.open_domain.inter Bop)
      (R.convex_domain.inter (transverseRect_convex _ _ _ _)).isPreconnected
      (R.natural.hol.mono inter_subset_left) (nG.hol.mono inter_subset_right) ⟨memR,mb⟩ ev
  let H := fun u => if u ∈ R.domain then R.f u else G u
  have nH : NaturalDevelopment q (R.domain ∪ B) H := R.natural.glue nG R.open_domain Bop agree
  let l := max R.l (x-δ)
  let rr := min R.r (x+δ)
  have xl : l < x := max_lt (by simpa [z] using memR.1) (by linarith)
  have xr : x < rr := lt_min (by simpa [z] using memR.2.1) (by linarith)
  have sub : transverseRect l rr R.b (T+δ) ⊆ R.domain ∪ B := by
    intro u hu
    rcases hu with ⟨hl,hr,hb,ht⟩
    by_cases h : u.im < R.t
    · exact Or.inl ⟨(le_max_left R.l (x-δ)).trans_lt hl,hr.trans_le (min_le_left _ _),hb,h⟩
    · have mt : m < R.t := by simpa [z] using memR.2.2.2
      exact Or.inr ⟨(le_max_right R.l (x-δ)).trans_lt hl,hr.trans_le (min_le_right _ _),
        (show T-δ < m by dsimp [m]; linarith).trans (mt.trans_le (le_of_not_gt h)),ht⟩
  let S : TransverseRectangle q A :=
    { l := l, r := rr, b := R.b, t := T+δ, lr := xl.trans xr,
      bottom := R.bottom, top := by linarith, f := H,
      natural := nH.mono sub,
      initial := by
        have wR : (x:ℂ) ∈ R.domain := ⟨by simpa [z] using memR.1,by simpa [z] using memR.2.1,by simpa using R.bottom,by simpa using R.top⟩
        have wS : (x:ℂ) ∈ transverseRect l rr R.b (T+δ) := ⟨by simpa using xl,by simpa using xr,by simpa using R.bottom,by simp; linarith⟩
        have ws : (x:ℂ) ∈ strip A.h := by simp [strip,A.hpos]
        have os : IsOpen (strip A.h) := isOpen_lt continuous_im.abs continuous_const
        have he : H =ᶠ[𝓝 (x:ℂ)] A.g := by
          filter_upwards [R.open_domain.mem_nhds wR,os.mem_nhds ws] with u hu hs
          exact (ite_eq_left hu).trans (R.initial ⟨hu,hs⟩)
        have cvstrip : Convex ℝ (strip A.h) := by
          have eq : strip A.h = Complex.imCLM ⁻¹' Ioo (-(A.h/2)) (A.h/2) := by
            ext u
            change |u.im| < A.h/2 ↔ -(A.h/2) < u.im ∧ u.im < A.h/2
            exact abs_lt
          rw [eq]
          exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
        exact holomorphic_eqOn_of_eventuallyEq ((transverseRect_open _ _ _ _).inter os)
          ((transverseRect_convex _ _ _ _).inter cvstrip).isPreconnected
          ((nH.mono sub).hol.mono inter_subset_left) (A.hol.mono inter_subset_right) ⟨wS,ws⟩ he }
  refine mem_iUnion.mpr ⟨S,?_⟩
  exact ⟨by simpa [S] using xl,by simpa [S] using xr,by simp [S]; linarith [R.bottom],by simp [S,δp]⟩

/-- A finite maximal pre-exit ray in a relatively compact open trap
terminates either at a singularity or on the boundary of the trap. -/
theorem finite_preexit_endpoint (closed : (Presentation.charts X).ClosedLeaves q)
    (A : Cylinder P) {U K : Set X} (uo : IsOpen U) (kc : IsCompact K) (uk : U ⊆ K)
    {x T : ℝ} (hT : 0 < T)
    (seg : ∀ t ∈ Ioo 0 T, (x:ℂ)+(t:ℂ)*I ∈ trappedDomain q A U)
    (stop : (x:ℂ)+(T:ℂ)*I ∉ trappedDomain q A U) :
    ∃ p ∈ K, Tendsto (fun t : ℝ => transverseDevelopment q A ((x:ℂ)+(t:ℂ)*I))
      (𝓝[<] T) (𝓝 p) ∧ (p ∈ singularSet q ∨ p ∈ frontier U) := by
  let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*I
  let D := transverseDomain q A
  let f := transverseDevelopment q A
  have sub (t : ℝ) (ht : t ∈ Ioo 0 T) : z t ∈ D ∧ f (z t) ∈ U :=
    verticalPreExit_subset (seg t ht)
  obtain ⟨p,pk,lim⟩ := finite_vertical_limit closed (transverseDomain_open q A)
    (transverseDevelopment_natural q A) kc hT (fun t ht => ⟨(sub t ht).1,uk (sub t ht).2⟩)
  refine ⟨p,pk,lim,?_⟩
  by_cases sing : p ∈ singularSet q
  · exact Or.inl sing
  · right
    have pd : z T ∈ D := transverseDomain_contains_regular_limit A hT (fun t ht => (sub t ht).1) lim sing
    have ct := ((transverseDevelopment_natural q A).hol.mdifferentiableAt
      ((transverseDomain_open q A).mem_nhds pd)).continuousAt
    have cz : Continuous z := continuous_const.add (continuous_ofReal.mul continuous_const)
    have lim' : Tendsto (fun t => f (z t)) (𝓝[<] T) (𝓝 (f (z T))) :=
      (ct.comp (f := z) cz.continuousAt).continuousWithinAt
    have eq := tendsto_nhds_unique lim lim'
    have cl : p ∈ closure U := mem_closure_of_tendsto lim
      ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from Ioo_mem_nhdsLT hT).mono (fun t ht => (sub t ht).2))
    rw [frontier,uo.interior_eq]
    refine ⟨cl,?_⟩
    intro pu
    apply stop
    have mid : T/2 ∈ Ioo 0 T := ⟨by linarith,by linarith⟩
    have hm := seg (T/2) mid
    have hx : 0 < x ∧ x < A.c := by simpa [z] using And.intro hm.1 hm.2.1
    change 0 < (z T).re ∧ (z T).re < A.c ∧ 0 < (z T).im ∧
      ∀ t ∈ Icc 0 (z T).im, ((z T).re:ℂ)+(t:ℂ)*I ∈ D ∩ f ⁻¹' U
    have re : (z T).re = x := by simp [z]
    have im : (z T).im = T := by simp [z]
    rw [re,im]
    refine ⟨hx.1,hx.2,hT,?_⟩
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt|heq
    · rcases lt_or_eq_of_le ht.1 with hpos|hzero
      · exact sub t ⟨hpos,hlt⟩
      · have h := hm.2.2.2 0 (by simp; linarith)
        simpa [← hzero] using h
    · subst t
      exact ⟨pd,show f (z T) ∈ U from eq ▸ pu⟩

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- The positive times in the pre-exit domain are downward closed. -/
theorem trappedDomain_earlier (A : Cylinder P) {U : Set X} {x t s : ℝ}
    (ht : (x:ℂ)+(t:ℂ)*I ∈ trappedDomain q A U) (sp : 0 < s) (st : s ≤ t) :
    (x:ℂ)+(s:ℂ)*I ∈ trappedDomain q A U := by
  change 0 < ((x:ℂ)+(t:ℂ)*I).re ∧ ((x:ℂ)+(t:ℂ)*I).re < A.c ∧
    0 < ((x:ℂ)+(t:ℂ)*I).im ∧ _ at ht
  change 0 < ((x:ℂ)+(s:ℂ)*I).re ∧ ((x:ℂ)+(s:ℂ)*I).re < A.c ∧
    0 < ((x:ℂ)+(s:ℂ)*I).im ∧ _
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,
    mul_one,sub_zero,add_zero,zero_add] at ht ⊢
  exact ⟨ht.1,ht.2.1,sp,fun r hr => ht.2.2.2 r ⟨hr.1,hr.2.trans st⟩⟩

/-- Every base that starts in an open relatively compact trap either
continues forever, ends at a singularity, or reaches the frontier. -/
theorem preexit_endpoint_classification (closed : (Presentation.charts X).ClosedLeaves q)
    (A : Cylinder P) {U K : Set X} (uo : IsOpen U) (kc : IsCompact K) (uk : U ⊆ K)
    {x : ℝ} (start : ∃ t > (0:ℝ), (x:ℂ)+(t:ℂ)*I ∈ trappedDomain q A U) :
    x ∈ eternalBases q A U ∨
      x ∈ endpointBases (transverseDevelopment q A) (trappedDomain q A U) (singularSet q) ∨
      x ∈ endpointBases (transverseDevelopment q A) (trappedDomain q A U) (frontier U) := by
  by_cases eternal : x ∈ eternalBases q A U
  · exact Or.inl eternal
  · right
    let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*I
    let W := trappedDomain q A U
    let S := {t : ℝ | z t ∈ W}
    obtain ⟨s,sp,sm⟩ := start
    have sne : S.Nonempty := ⟨s,sm⟩
    change ¬ (∀ t > (0:ℝ), z t ∈ W) at eternal
    push Not at eternal
    obtain ⟨b,bp,bn⟩ := eternal
    have bd : BddAbove S := ⟨b,fun t ht => le_of_not_gt (fun h => bn (trappedDomain_earlier A ht bp h.le))⟩
    let T := sSup S
    have Tp : 0 < T := sp.trans_le (le_csSup bd sm)
    have seg (t : ℝ) (ht : t ∈ Ioo 0 T) : z t ∈ W := by
      obtain ⟨r,hr,tr⟩ := exists_lt_of_lt_csSup sne ht.2
      exact trappedDomain_earlier A hr ht.1 tr.le
    have stop : z T ∉ W := by
      intro h
      have cz : Continuous z := continuous_const.add (continuous_ofReal.mul continuous_const)
      obtain ⟨ε,ep,ball⟩ := Metric.isOpen_iff.mp ((trappedDomain_open q A uo).preimage cz) T h
      have hm : T+ε/2 ∈ Metric.ball T ε := by
        rw [Metric.mem_ball,Real.dist_eq,show T+ε/2-T=ε/2 by ring,abs_of_pos (by linarith)]
        linarith
      have le := le_csSup bd (show T+ε/2 ∈ S from ball hm)
      linarith
    obtain ⟨p,pk,lim,sing|edge⟩ := finite_preexit_endpoint closed A uo kc uk Tp seg stop
    · exact Or.inl ⟨T,Tp,p,sing,seg,lim⟩
    · exact Or.inr ⟨T,Tp,p,edge,seg,lim⟩

/-- Almost every forward base that starts in the relatively compact
trap reaches its boundary, conditional only on pre-exit injectivity. -/
theorem nonexitBases_null [SecondCountableTopology X]
    (closed : (Presentation.charts X).ClosedLeaves q) (pc : P.Countable)
    (A : Cylinder P) {U K : Set X} (uo : IsOpen U) (kc : IsCompact K) (uk : U ⊆ K)
    (inj : InjOn (transverseDevelopment q A) (trappedDomain q A U)) :
    MeasureTheory.volume {x : ℝ | (∃ t > (0:ℝ), (x:ℂ)+(t:ℂ)*I ∈ trappedDomain q A U) ∧
      x ∉ endpointBases (transverseDevelopment q A) (trappedDomain q A U) (frontier U)} = 0 := by
  apply measure_mono_null _ (exceptionalBases_null q closed pc A uo kc uk inj)
  intro x hx
  rcases preexit_endpoint_classification closed A uo kc uk hx.1 with eternal|sing|edge
  · exact Or.inr eternal
  · exact Or.inl sing
  · exact (hx.2 edge).elim

end RiemannSurface.Flat
