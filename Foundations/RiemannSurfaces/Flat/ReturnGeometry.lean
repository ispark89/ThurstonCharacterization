/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.RegularContinuation
public import Foundations.RiemannSurfaces.Flat.GeodesicPolygons
public import Foundations.SurfaceTopology.Bigon.PlanarReturnDisk

@[expose] public section
open Complex Set Filter Topology Surface Surface.FiniteType
open scoped Manifold ContDiff OnePoint unitInterval Pointwise
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} {q : QuadraticDifferential P}

omit [T2Space X] in
/-- Two regular unit developments meeting at a point have matching
germs after a translation and a possible reversal. -/
theorem NaturalDevelopment.match_germs {D E : Set ℂ} {f g : ℂ → X}
    (nf : NaturalDevelopment q D f) (ng : NaturalDevelopment q E g)
    (od : IsOpen D) (oe : IsOpen E) {u v : ℂ} (ud : u ∈ D) (ve : v ∈ E)
    (meet : f u = g v) :
    ∃ s : ℂ, s^2 = 1 ∧ f =ᶠ[𝓝 u] (g ∘ fun z => v+s*(z-u)) := by
  have reg : f u ∉ singularSet q := by
    intro h
    rcases h with h|h
    · exact nf.avoids u ud h
    · let e : Coordinate X := ⟨chartAt ℂ (f u),chart_mem_atlas _ _⟩
      have src : f u ∈ e.val.source := mem_chart_source _ _
      have eq := nf.unit u ud e src
      rw [unmarkedZeros_coeff_zero q h e src,zero_mul] at eq
      exact zero_ne_one eq
  obtain ⟨U,V,φ,k,uo,vo,pu,v0,f0,g0,phiv,gu,li,ri,ct,nk,loc⟩ := regular_local_development reg
  have gv : g v ∈ U := meet ▸ pu
  have fa := loc od nf u ud pu
  have ga := loc oe ng v ve gv
  let s := deriv (φ ∘ f) u / deriv (φ ∘ g) v
  have gn : deriv (φ ∘ g) v ≠ 0 := fun h => by simp [h] at ga
  have ss : s^2 = 1 := by simp [s,div_pow,fa.2,ga.2]
  let τ : ℂ → ℂ := fun z => v+s*(z-u)
  have τu : τ u = v := by simp [τ]
  have dτ (z : ℂ) : HasDerivAt τ s z := by
    simpa [τ] using (((hasDerivAt_id' z).sub_const u).const_mul s).const_add v
  have τc := (dτ u).continuousAt
  let a := φ ∘ f
  let b := φ ∘ g ∘ τ
  have ab : deriv a u = deriv b u := by
    have h := (ga.1.differentiableAt.hasDerivAt.comp_of_eq u (dτ u) τu.symm).deriv
    change deriv b u = _ at h
    rw [h,show deriv (φ ∘ g) v*s = deriv (φ ∘ f) u by dsimp [s]; field_simp]
  have a0 : a u = b u := by simp [a,b,τ,meet]
  have ba : AnalyticAt ℂ b u := ga.1.comp_of_eq
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))) τu
  have na := fa.1
  have da : deriv a u ≠ 0 := fun eq => by
    change deriv (φ ∘ f) u = 0 at eq
    simp [eq] at fa
  have ne : deriv a u ≠ -deriv a u := by
    intro eq
    exact da (by linear_combination eq / 2)
  have evA : ∀ᶠ z in 𝓝 u, z ∈ D ∧ f z ∈ U :=
    (show ∀ᶠ z in 𝓝 u, z ∈ D from od.mem_nhds ud).and
      ((nf.hol.mdifferentiableAt (od.mem_nhds ud)).continuousAt (uo.mem_nhds pu))
  have evB : ∀ᶠ z in 𝓝 u, τ z ∈ E ∧ g (τ z) ∈ U := by
    have hh : ∀ᶠ z in 𝓝 v, z ∈ E ∧ g z ∈ U :=
      (show ∀ᶠ z in 𝓝 v, z ∈ E from oe.mem_nhds ve).and
        ((ng.hol.mdifferentiableAt (oe.mem_nhds ve)).continuousAt (uo.mem_nhds gv))
    exact τc.tendsto (τu.symm ▸ hh)
  have evD : ∀ᶠ z in 𝓝 u, deriv a z ≠ -deriv a u ∧ deriv b z ≠ -deriv a u :=
    (na.deriv.continuousAt.eventually_ne ne).and
      (ba.deriv.continuousAt.eventually_ne (by rw [← ab]; exact ne))
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp (evA.and (evB.and evD))
  have eqB : EqOn a b (Metric.ball u r) := by
    apply Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
    · intro z hz
      exact (loc od nf z (ball hz).1.1 (ball hz).1.2).1.differentiableAt.differentiableWithinAt
    · intro z hz
      have h := (loc oe ng (τ z) (ball hz).2.1.1 (ball hz).2.1.2).1
      exact (h.differentiableAt.comp z (dτ z).differentiableAt).differentiableWithinAt
    · intro z hz
      have h := ball hz
      have asq := (loc od nf z h.1.1 h.1.2).2
      have bsq := (loc oe ng (τ z) h.2.1.1 h.2.1.2).2
      have ch := ((loc oe ng (τ z) h.2.1.1 h.2.1.2).1.differentiableAt.hasDerivAt.comp z (dτ z)).deriv
      change deriv b z = _ at ch
      have bs : (deriv b z)^2 = 1 := by rw [ch,mul_pow,bsq,ss,mul_one]
      have ea := (sq_eq_sq_iff_eq_or_eq_neg.mp (asq.trans fa.2.symm)).resolve_right h.2.2.1
      have eb := (sq_eq_sq_iff_eq_or_eq_neg.mp (bs.trans fa.2.symm)).resolve_right h.2.2.2
      exact ea.trans eb.symm
    · exact Metric.mem_ball_self rp
    · exact a0
  refine ⟨s,ss,?_⟩
  filter_upwards [Metric.ball_mem_nhds u rp] with z hz
  have h := ball hz
  exact (li h.1.2).symm.trans ((congrArg k (eqB hz)).trans (li h.2.1.2))

/-- A simple return to a proper planar line cuts off a disk; if the
actual flat cap has a finite geodesic triangulation with the indicated
boundary and interior angles, Gauss–Bonnet excludes this return.
The existence of this triangulation is deliberately an explicit
hypothesis, not an axiom. -/
theorem no_triangulated_planar_return {u : ℝ → ℂ} (hu : IsClosedEmbedding u)
    (a : I → ℂ) (ca : Continuous a) (ia : Function.Injective a)
    (l : a 0 ∈ range u) (r : a 1 ∈ range u)
    (inside : ∀ t : I, t ≠ 0 → t ≠ 1 → a t ∉ range u)
    {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
    (triangulate : ∀ B : Set ℂ, Nonempty (Surface.Disk.UnitDisk ≃ₜ B) →
      range a ⊆ frontier B → frontier B ⊆ range a ∪ range u →
      Disjoint (interior B) (range a ∪ range u) →
      ∃ (T : PolygonTriangulation V E F) (corners : Finset V),
        (Fintype.card V : ℝ) - Fintype.card E + Fintype.card F = 1 ∧
        corners.card ≤ 2 ∧ corners ⊆ T.boundaryV ∧
        (∀ v ∉ T.boundaryV, 2 ≤ T.totalAngle v) ∧
        (∀ v ∈ T.boundaryV, v ∉ corners → 1 ≤ T.totalAngle v) ∧
        (∀ v ∈ corners, 0 < T.totalAngle v)) : False := by
  obtain ⟨B,hB,b1,b2,b3⟩ := Surface.Bigon.proper_line_return_disk hu a ca ia l r inside
  obtain ⟨T,C,disk,hc,cb,i,side,pos⟩ := triangulate B hB b1 b2 b3
  exact T.no_geodesic_digon disk C hc cb i side pos

/-- The precise return obstruction needed for pre-exit injectivity:
no regular natural vertical segment can join two points of the core.
In applications it must be proved geometrically in the cyclic cover. -/
def NoVerticalReturn (q : QuadraticDifferential P) (A : Cylinder P) : Prop :=
  ∀ (D : Set ℂ) (f : ℂ → X), IsOpen D → NaturalDevelopment q D f →
    ∀ (x a b : ℝ), a < b →
      (∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ D) →
      f ((x:ℂ)+(a:ℂ)*Complex.I) ∈ A.core → f ((x:ℂ)+(b:ℂ)*Complex.I) ∉ A.core

/-- No-return implies no-intersection of the maximal developing map
above one period of the real axis. Both signs of the overlap derivative
are treated: opposite directions are glued to a returning segment. -/
theorem transverseDevelopment_injective_of_noReturn (A : Cylinder P)
    (nr : NoVerticalReturn q A) :
    InjOn (transverseDevelopment q A)
      {u ∈ transverseDomain q A | 0 < u.re ∧ u.re < A.c ∧ 0 < u.im} := by
  classical
  intro u hu v hv meet
  obtain ⟨R,ur⟩ := mem_iUnion.mp hu.1
  obtain ⟨S,vs⟩ := mem_iUnion.mp hv.1
  have er := transverseDevelopment_eq q A R
  have es := transverseDevelopment_eq q A S
  have m : R.f u = S.f v := (er ur).symm.trans (meet.trans (es vs))
  obtain ⟨s,ss,ev⟩ := R.natural.match_germs S.natural R.open_domain S.open_domain ur vs m
  let τ : ℂ → ℂ := fun z => v+s*(z-u)
  let E := τ ⁻¹' S.domain
  let G := S.f ∘ τ
  have τu : τ u = v := by simp [τ]
  have ct : Continuous τ := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have oe : IsOpen E := S.open_domain.preimage ct
  have affine_eq : τ = (fun z => s*(z-(u-s*v))) := by
    funext z
    dsimp [τ]
    linear_combination -v*ss
  have nG : NaturalDevelopment q E G := by
    change NaturalDevelopment q (τ ⁻¹' S.domain) (S.f ∘ τ)
    rw [affine_eq]
    exact S.natural.affine_precomp S.open_domain ss
  have cv : Convex ℝ E := by
    rcases sq_eq_one_iff.mp ss with h|h
    · have eq : τ = fun z => z+(v-u) := by funext z; simp [τ,h]; ring
      change Convex ℝ (τ ⁻¹' S.domain)
      rw [eq]
      exact S.convex_domain.translate_preimage_left _
    · have eq : τ = fun z => -z+(v+u) := by funext z; simp [τ,h]; ring
      change Convex ℝ (τ ⁻¹' S.domain)
      rw [eq]
      have eq : ((fun z : ℂ => -z+(v+u)) ⁻¹' S.domain) = -((fun z : ℂ => z+(v+u)) ⁻¹' S.domain) := by
        ext z; simp
      rw [eq]
      exact (S.convex_domain.translate_preimage_left (v+u)).neg
  have ue : u ∈ E := by change τ u ∈ S.domain; rwa [τu]
  have ag : EqOn R.f G (R.domain ∩ E) :=
    holomorphic_eqOn_of_eventuallyEq (R.open_domain.inter oe)
      (R.convex_domain.inter cv).isPreconnected
      (R.natural.hol.mono inter_subset_left) (nG.hol.mono inter_subset_right) ⟨ur,ue⟩ ev
  let H := fun z => if z ∈ R.domain then R.f z else G z
  have nH : NaturalDevelopment q (R.domain ∪ E) H := R.natural.glue nG R.open_domain oe ag
  have hR (z : ℂ) (hz : z ∈ R.domain) : H z = R.f z := ite_eq_left hz
  have hE (z : ℂ) (hz : z ∈ E) : H z = G z := by
    by_cases h : z ∈ R.domain
    · exact (ite_eq_left h).trans (ag ⟨h,hz⟩)
    · exact ite_eq_right h
  let z := fun t : ℝ => (u.re:ℂ)+(t:ℂ)*Complex.I
  let T := if s = 1 then u.im-v.im else u.im+v.im
  have zu : z u.im = u := Complex.re_add_im u
  have z0 : z 0 = (u.re:ℂ) := by simp [z]
  have zr (t : ℝ) (ht : t ∈ Icc 0 u.im) : z t ∈ R.domain := by
    exact ⟨by simpa [z] using ur.1,by simpa [z] using ur.2.1,
      by simpa [z] using R.bottom.trans_le ht.1,by simpa [z] using ht.2.trans_lt ur.2.2.2⟩
  have τT : τ (z T) = (v.re:ℂ) := by
    rcases sq_eq_one_iff.mp ss with h|h
    · simp [T,h,τ,z]
      apply Complex.ext <;> simp
    · have hh : s ≠ 1 := by rw [h]; norm_num
      have hT : T = u.im+v.im := ite_eq_right hh
      rw [hT]
      apply Complex.ext <;> simp [h,τ,z]
  have zS0 : (v.re:ℂ) ∈ S.domain :=
    ⟨by simpa using vs.1,by simpa using vs.2.1,by simpa using S.bottom,by simpa using S.top⟩
  have zTE : z T ∈ E := by change τ (z T) ∈ S.domain; rwa [τT]
  have ze (t : ℝ) (ht : t ∈ uIcc T u.im) : z t ∈ E := by
    change τ (z t) ∈ S.domain
    rcases sq_eq_one_iff.mp ss with h|h
    · have hT : T = u.im-v.im := by simp [T,h]
      have le : T ≤ u.im := by rw [hT]; linarith [hv.2.2.2]
      rw [uIcc_of_le le,hT] at ht
      refine ⟨?_,?_,?_,?_⟩ <;> simp [τ,h,z]
      · exact vs.1
      · exact vs.2.1
      · linarith [S.bottom,ht.1]
      · linarith [vs.2.2.2,ht.2]
    · have hh : s ≠ 1 := by rw [h]; norm_num
      have hT : T = u.im+v.im := by simp [T,hh]
      have le : u.im ≤ T := by rw [hT]; linarith [hv.2.2.2]
      rw [uIcc_comm,uIcc_of_le le,hT] at ht
      refine ⟨?_,?_,?_,?_⟩ <;> simp [τ,h,z]
      · exact vs.1
      · exact vs.2.1
      · linarith [S.bottom,ht.2]
      · linarith [vs.2.2.2,ht.1]
  have c0 : H (z 0) ∈ A.core := by
    have m0 := zr 0 ⟨le_rfl,hu.2.2.2.le⟩
    rw [hR _ m0,R.initial ⟨m0,by simp [z,strip,A.hpos]⟩,z0]
    exact ⟨u.re,rfl⟩
  have cT : H (z T) ∈ A.core := by
    rw [hE _ zTE]
    change S.f (τ (z T)) ∈ A.core
    rw [τT,S.initial ⟨zS0,by simp [strip,A.hpos]⟩]
    exact ⟨v.re,rfl⟩
  have T0 : T = 0 := by
    rcases lt_trichotomy T 0 with h|h|h
    · have cover (t : ℝ) (ht : t ∈ Icc T 0) : z t ∈ R.domain ∪ E :=
        Or.inr (ze t (by rw [uIcc_of_le (h.le.trans hu.2.2.2.le)]; exact ⟨ht.1,ht.2.trans hu.2.2.2.le⟩))
      exact (nr _ H (R.open_domain.union oe) nH u.re T 0 h cover cT c0).elim
    · exact h
    · have cover (t : ℝ) (ht : t ∈ Icc 0 T) : z t ∈ R.domain ∪ E := by
        by_cases p : t ≤ u.im
        · exact Or.inl (zr t ⟨ht.1,p⟩)
        · exact Or.inr (ze t (by rw [uIcc_comm,uIcc_of_le ((le_of_not_ge p).trans ht.2)]; exact ⟨le_of_not_ge p,ht.2⟩))
      exact (nr _ H (R.open_domain.union oe) nH u.re 0 T h cover c0 cT).elim
  have imi : u.im = v.im := by
    rcases sq_eq_one_iff.mp ss with h|h
    · simp [T,h] at T0
      linarith
    · have hh : s ≠ 1 := by rw [h]; norm_num
      simp [T,hh] at T0
      linarith [hu.2.2.2,hv.2.2.2]
  have coreEq : A.g (u.re:ℂ) = A.g (v.re:ℂ) := by
    have m0 := zr 0 ⟨le_rfl,hu.2.2.2.le⟩
    have h1 := R.initial ⟨m0,by simp [z,strip,A.hpos]⟩
    have h2 := S.initial ⟨zS0,by simp [strip,A.hpos]⟩
    have z0E : z 0 ∈ E := T0 ▸ zTE
    have h3 := hE _ z0E
    rw [hR _ m0] at h3
    have τ0 := τT
    rw [T0] at τ0
    change R.f (z 0) = S.f (τ (z 0)) at h3
    rw [τ0,h2,h1,z0] at h3
    exact h3
  have ush : (u.re:ℂ) ∈ strip A.h := by simp [strip,A.hpos]
  have vsh : (v.re:ℂ) ∈ strip A.h := by simp [strip,A.hpos]
  rcases (A.embedded _ ush _ vsh).mp coreEq with ⟨k,hk⟩
  have kr : u.re = v.re + (k:ℝ)*A.c := by
    simpa using congrArg Complex.re hk
  have k0 : k = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with kn|kp
    · have ki : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right ki A.cpos.le,hu.2.1,hv.2.2.1]
    · have ki : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_right ki A.cpos.le,hv.2.1,hu.2.2.1]
  exact Complex.ext (by simpa [k0] using kr) imi

/-- Under the geometric no-return statement, all the exceptional-set
arguments now apply to the actual maximal development. -/
theorem nonexitBases_null_of_noReturn [SecondCountableTopology X]
    (closed : (Presentation.charts X).ClosedLeaves q) (pc : P.Countable)
    (A : Cylinder P) (nr : NoVerticalReturn q A)
    {U K : Set X} (uo : IsOpen U) (kc : IsCompact K) (uk : U ⊆ K) :
    MeasureTheory.volume {x : ℝ | (∃ t > (0:ℝ), (x:ℂ)+(t:ℂ)*Complex.I ∈ trappedDomain q A U) ∧
      x ∉ endpointBases (transverseDevelopment q A) (trappedDomain q A U) (frontier U)} = 0 := by
  apply nonexitBases_null closed pc A uo kc uk
  apply (transverseDevelopment_injective_of_noReturn A nr).mono
  intro z hz
  exact ⟨(verticalPreExit_subset hz).1,hz.1,hz.2.1,hz.2.2.1⟩

end RiemannSurface.Flat
