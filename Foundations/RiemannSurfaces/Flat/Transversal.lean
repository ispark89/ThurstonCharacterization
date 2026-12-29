/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.ProngReturns

/-! Regular maximal development from an arbitrary bounded transversal,
not necessarily in a cylinder. -/
@[expose] public section
open Complex Surface Surface.FiniteType Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}
structure Transversal (q : QuadraticDifferential P) where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ
  lr : l < r
  bottom : b < 0
  top : 0 < t
  g : ℂ → X
  natural : NaturalDevelopment q (transverseRect l r b t) g

section Development
/-- A rectangular continuation across the original real axis. -/
structure SectionRectangle (q : QuadraticDifferential P) (A : Transversal q) where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ
  lr : l < r
  bottom : b < 0
  top : 0 < t
  f : ℂ → X
  natural : NaturalDevelopment q (transverseRect l r b t) f
  lo : A.l ≤ l
  hi : r ≤ A.r
  initial : ∀ x ∈ Ioo l r, f =ᶠ[𝓝 (x:ℂ)] A.g

namespace SectionRectangle
variable {q : QuadraticDifferential P} {A : Transversal q}

def domain (R : SectionRectangle q A) := transverseRect R.l R.r R.b R.t

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem open_domain (R : SectionRectangle q A) : IsOpen R.domain :=
  transverseRect_open _ _ _ _

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem convex_domain (R : SectionRectangle q A) : Convex ℝ R.domain :=
  transverseRect_convex _ _ _ _

theorem agree (R S : SectionRectangle q A) : EqOn R.f S.f (R.domain ∩ S.domain) := by
  intro z hz
  let w : ℂ := (z.re : ℂ)
  have hwR : w ∈ R.domain := by
    rcases hz.1 with ⟨h1,h2,_,_⟩
    exact ⟨by simpa [w] using h1,by simpa [w] using h2,by simpa [w] using R.bottom,by simpa [w] using R.top⟩
  have hwS : w ∈ S.domain := by
    rcases hz.2 with ⟨h1,h2,_,_⟩
    exact ⟨by simpa [w] using h1,by simpa [w] using h2,by simpa [w] using S.bottom,by simpa [w] using S.top⟩
  have ev : R.f =ᶠ[𝓝 w] S.f :=
    (R.initial z.re ⟨hz.1.1,hz.1.2.1⟩).trans
      (S.initial z.re ⟨hz.2.1,hz.2.2.1⟩).symm
  exact holomorphic_eqOn_of_eventuallyEq (R.open_domain.inter S.open_domain)
    (R.convex_domain.inter S.convex_domain).isPreconnected
    (R.natural.hol.mono inter_subset_left) (S.natural.hol.mono inter_subset_right)
    ⟨hwR,hwS⟩ ev hz

end SectionRectangle

variable (q : QuadraticDifferential P) (A : Transversal q)

/-- The union of all genuine rectangular continuations, not a postulated
global developing map. -/
def sectionDomain : Set ℂ := ⋃ R : SectionRectangle q A, R.domain

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem sectionDomain_open : IsOpen (sectionDomain q A) :=
  isOpen_iUnion fun R => R.open_domain

open Classical in
def sectionDevelopment (z : ℂ) : X :=
  if h : ∃ R : SectionRectangle q A, z ∈ R.domain then h.choose.f z else A.g z

theorem sectionDevelopment_eq (R : SectionRectangle q A) :
    EqOn (sectionDevelopment q A) R.f R.domain := by
  intro z hz
  unfold sectionDevelopment
  have h : ∃ S : SectionRectangle q A, z ∈ S.domain := ⟨R,hz⟩
  rw [dite_eq_left h]
  exact h.choose.agree R ⟨h.choose_spec,hz⟩

theorem sectionDevelopment_natural :
    NaturalDevelopment q (sectionDomain q A) (sectionDevelopment q A) := by
  have local_eq (z : ℂ) (hz : z ∈ sectionDomain q A) :
      ∃ R : SectionRectangle q A, z ∈ R.domain ∧
        sectionDevelopment q A =ᶠ[𝓝 z] R.f := by
    obtain ⟨R,hR⟩ := mem_iUnion.mp hz
    exact ⟨R,hR,(show ∀ᶠ w in 𝓝 z, w ∈ R.domain from R.open_domain.mem_nhds hR).mono
      (fun w hw => sectionDevelopment_eq q A R hw)⟩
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
    have d : (e.val ∘ sectionDevelopment q A) =ᶠ[𝓝 z] (e.val ∘ R.f) :=
      ev.mono (fun w hw => congrArg e.val hw)
    rw [ev.eq_of_nhds,d.deriv_eq]
    exact R.natural.unit z hR e (ev.eq_of_nhds ▸ he)


theorem transversal_initial (x : ℝ) (hx : x ∈ Ioo A.l A.r) :
    (x:ℂ) ∈ sectionDomain q A ∧ sectionDevelopment q A =ᶠ[𝓝 (x:ℂ)] A.g := by
  let R : SectionRectangle q A := {
    l := A.l, r := A.r, b := A.b, t := A.t,
    lr := A.lr, bottom := A.bottom, top := A.top,
    f := A.g, natural := A.natural, lo := le_rfl, hi := le_rfl,
    initial := fun _ _ => Filter.EventuallyEq.rfl }
  have mem : (x:ℂ) ∈ R.domain := by
    exact ⟨by simpa [R] using hx.1,by simpa [R] using hx.2,
      by simpa [R] using A.bottom,by simpa [R] using A.top⟩
  exact ⟨mem_iUnion.mpr ⟨R,mem⟩,
    (show ∀ᶠ z in 𝓝 (x:ℂ), z ∈ R.domain from R.open_domain.mem_nhds mem).mono
      fun _ hw => sectionDevelopment_eq q A R hw⟩

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
/-- Vertical continuation has no gaps between the core and a point reached
by a rectangular continuation. -/
theorem sectionDomain_vertical {z : ℂ} (hz : z ∈ sectionDomain q A)
    {s : ℝ} (hs : s ∈ uIcc 0 z.im) :
    ((z.re : ℂ) + (s : ℂ)*I) ∈ sectionDomain q A := by
  obtain ⟨R,hR⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨R,?_⟩
  rcases hR with ⟨hl,hr,hb,ht⟩
  simp only [uIcc,mem_Icc] at hs
  change R.l < (_ : ℂ).re ∧ (_ : ℂ).re < R.r ∧
    R.b < (_ : ℂ).im ∧ (_ : ℂ).im < R.t
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  exact ⟨hl,hr,(lt_min R.bottom hb).trans_le hs.1,hs.2.trans_lt (max_lt R.top ht)⟩


end Development

theorem sectionDomain_contains_regular_limit {q : QuadraticDifferential P} (A : Transversal q) {x T : ℝ}
    (hT : 0 < T)
    (seg : ∀ t ∈ Ioo 0 T, (x:ℂ)+(t:ℂ)*I ∈ sectionDomain q A)
    {p : X} (lim : Tendsto (fun t : ℝ => sectionDevelopment q A ((x:ℂ)+(t:ℂ)*I))
      (𝓝[<] T) (𝓝 p)) (reg : p ∉ singularSet q) :
    (x:ℂ)+(T:ℂ)*I ∈ sectionDomain q A := by
  classical
  let D := sectionDomain q A
  let f := sectionDevelopment q A
  let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*I
  have op : IsOpen D := sectionDomain_open q A
  have nd : NaturalDevelopment q D f := sectionDevelopment_natural q A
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
  have fr : EqOn f R.f R.domain := sectionDevelopment_eq q A R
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
  let S : SectionRectangle q A :=
    { l := l, r := rr, b := R.b, t := T+δ, lr := xl.trans xr,
      bottom := R.bottom, top := by linarith, f := H,
      natural := nH.mono sub,
      lo := R.lo.trans (le_max_left _ _),
      hi := (min_le_left _ _).trans R.hi,
      initial := by
        intro y hy
        have yr : y ∈ Ioo R.l R.r := ⟨(le_max_left _ _).trans_lt hy.1,
          hy.2.trans_le (min_le_left _ _)⟩
        have wR : (y:ℂ) ∈ R.domain := ⟨by simpa using yr.1,by simpa using yr.2,
          by simpa using R.bottom,by simpa using R.top⟩
        filter_upwards [R.open_domain.mem_nhds wR,R.initial y yr] with u hu h
        exact (ite_eq_left hu).trans h }
  refine mem_iUnion.mpr ⟨S,?_⟩
  exact ⟨by simpa [S] using xl,by simpa [S] using xr,by simp [S]; linarith [R.bottom],by simp [S,δp]⟩



/-- A maximal regular departure from an arbitrary transverse segment is
either defined forever or terminates at a zero or marked point. -/
theorem section_continuation_dichotomy [CompactSpace X] [ConnectedSpace X]
    {q : QuadraticDifferential P} (nz : ∃ x, x ∉ q.zeroLocus) (A : Transversal q)
    {x : ℝ} (hx : x ∈ Ioo A.l A.r) :
    (∀ t ≥ 0, verticalPoint x t ∈ sectionDomain q A) ∨
    ∃ T > 0, ∃ p ∈ singularSet q,
      (∀ t ∈ Ico 0 T, verticalPoint x t ∈ sectionDomain q A) ∧
      Tendsto (fun t => sectionDevelopment q A (verticalPoint x t)) (𝓝[<] T) (𝓝 p) := by
  let D := sectionDomain q A
  let f := sectionDevelopment q A
  let E := {t : ℝ | 0 ≤ t ∧ verticalPoint x t ∈ D}
  have op := sectionDomain_open q A
  have nd := sectionDevelopment_natural q A
  have zero : 0 ∈ E := ⟨le_rfl,by simpa [verticalPoint] using (transversal_initial q A x hx).1⟩
  have earlier {t : ℝ} (ht : t ∈ E) {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ E := by
    have h := sectionDomain_vertical q A ht.2 (s := s)
    have hu : s ∈ uIcc 0 (verticalPoint x t).im := by
      simpa [verticalPoint,uIcc_of_le ht.1] using hs
    exact ⟨hs.1,by simpa [verticalPoint] using h hu⟩
  by_cases bd : BddAbove E
  · right
    let T := sSup E
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), verticalPoint x t ∈ D :=
      (verticalPoint_continuous x).continuousAt (op.mem_nhds zero.2)
    obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp ev
    have half : r/2 ∈ E := ⟨by linarith,ball (by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < r/2)]; linarith)⟩
    have tp : 0 < T := (show 0 < r/2 by linarith).trans_le (le_csSup bd half)
    have seg (t : ℝ) (ht : t ∈ Ico 0 T) : verticalPoint x t ∈ D := by
      obtain ⟨s,hs,ts⟩ := exists_lt_of_lt_csSup ⟨0,zero⟩ ht.2
      exact (earlier hs ⟨ht.1,ts.le⟩).2
    obtain ⟨p,lim⟩ := finite_vertical_limit_of_nonzero nz op nd tp
      (fun t ht => seg t (Ioo_subset_Ico_self ht))
    refine ⟨T,tp,p,?_,seg,lim⟩
    by_contra reg
    have pd := sectionDomain_contains_regular_limit A tp (fun t ht => seg t (Ioo_subset_Ico_self ht)) lim reg
    have e : ∀ᶠ t in 𝓝 T, verticalPoint x t ∈ D :=
      (verticalPoint_continuous x).continuousAt (op.mem_nhds pd)
    obtain ⟨d,dp,b⟩ := Metric.eventually_nhds_iff.mp e
    have mem : T+d/2 ∈ E := ⟨by linarith,b (by rw [Real.dist_eq,show T+d/2-T=d/2 by ring,abs_of_pos (by linarith : 0 < d/2)]; linarith)⟩
    have le := le_csSup bd mem
    change T+d/2 ≤ T at le
    linarith
  · left
    intro t ht
    obtain ⟨s,hs,ts⟩ := not_bddAbove_iff.mp bd t
    exact (earlier hs ⟨ht,ts.le⟩).2

end RiemannSurface.Flat
