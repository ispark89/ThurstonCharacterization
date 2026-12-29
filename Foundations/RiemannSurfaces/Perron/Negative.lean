/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.FiniteModels
public import Foundations.RiemannSurfaces.Perron.LittlePicard
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section
open Topology TopologicalSpace Filter Set Metric Complex Surface Surface.Collar Thurston
open scoped Manifold ContDiff Classical Thurston.Sphere OnePoint
noncomputable section
namespace Uniformization.Perron

theorem picard_two {f : ℂ → ℂ} (d : Differentiable ℂ f) {a b : ℂ} (n : a ≠ b)
    (ha : ∀ z, f z ≠ a) (hb : ∀ z, f z ≠ b) (x y : ℂ) : f x = f y := by
  have t := sub_ne_zero.mpr n.symm
  have q := little_picard ((d.sub_const a).div_const (b-a))
    (fun z => div_ne_zero (sub_ne_zero.mpr (ha z)) t)
    (fun z h => hb z (sub_left_inj.mp ((div_eq_one_iff_eq t).mp h))) x y
  exact sub_left_inj.mp ((div_left_inj₀ t).mp q)

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

lemma hol_entire {f : Z → ℂ} (d : Hol f univ) {g : ℂ → Z}
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : Differentiable ℂ (f ∘ g) := by
  have df : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x =>
    scalar_mdiff (d _ (chart_mem_atlas ℂ x) _ (mem_chart_target _ _) (mem_univ _)).differentiableAt
  exact mdifferentiable_iff_differentiable.mp (df.comp h)

lemma sphere_picard {f : ℂ → OnePoint ℂ} (d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {a b c : OnePoint ℂ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : ∀ z, f z ≠ a) (hb : ∀ z, f z ≠ b) (hc : ∀ z, f z ≠ c) (x y : ℂ) :
    f x = f y := by
  obtain ⟨T,h,t⟩ := Sphere.send_to_infty a
  obtain ⟨B,e⟩ := OnePoint.ne_infty_iff_exists.mp
    (show T b ≠ (∞ : OnePoint ℂ) from fun u => ab (T.injective (t.trans u.symm)))
  obtain ⟨C,l⟩ := OnePoint.ne_infty_iff_exists.mp
    (show T c ≠ (∞ : OnePoint ℂ) from fun u => ac (T.injective (t.trans u.symm)))
  choose g q using fun z => OnePoint.ne_infty_iff_exists.mp
    (show T (f z) ≠ (∞ : OnePoint ℂ) from fun u => ha z (T.injective (u.trans t.symm)))
  have dg : Differentiable ℂ g := by
    intro z
    have u := ((inCharts (f := T ∘ f) (mem_chart_source ℂ z)
      (mem_chart_source ℂ (T (f z)))).mp (h.comp d z)).2
    rw [←q z,Sphere.chart_coe] at u
    have eq : Sphere.south ∘ (T ∘ f) ∘ (chartAt ℂ z).symm = g := by
      funext w
      change Sphere.south (T (f w)) = _
      rw [←q w,Sphere.south_coe]
    rw [eq] at u
    exact u
  have v := picard_two dg (show B ≠ C by rintro rfl; exact bc (T.injective (e.symm.trans l)))
    (fun z k => hb z (T.injective ((q z).symm.trans ((congrArg OnePoint.some k).trans e))))
    (fun z k => hc z (T.injective ((q z).symm.trans ((congrArg OnePoint.some k).trans l)))) x y
  exact T.injective (by rw [←q x,←q y,v])

lemma lift_entire {E : Type} [TopologicalSpace E] {p : E → Z} (h : IsCoveringMap p)
    {g : ℂ → E} (c : Continuous g) (d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (p ∘ g)) :
    letI := liftAtlas h
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
  let := liftAtlas h
  let := lift_manifold h
  intro z
  refine (inCharts (f := g) (mem_chart_source ℂ z)
    (mem_chart_source ℂ (g z))).mpr ⟨c.continuousAt,?_⟩
  have e : chartAt ℂ (g z) ∘ g = chartAt ℂ (p (g z)) ∘ (p ∘ g) :=
    funext fun w => lift_apply h (g z) (g w)
  rw [←Function.comp_assoc,e,Function.comp_assoc]
  exact ((inCharts (f := p ∘ g) (mem_chart_source ℂ z)
    (mem_chart_source ℂ (p (g z)))).mp (d z)).2

set_option backward.isDefEq.respectTransparency.types false in
omit [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] in
lemma universal_large [T2Space Z] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → Z} (h : IsCoveringMap p) (sur : Function.Surjective p)
    (inf : ∃ z, Infinite (FundamentalGroup Z z)) :
    NoncompactSpace E ∧ ∃ z, Infinite ↥(p ⁻¹' {z}) := by
  obtain ⟨z,iz⟩ := inf
  obtain ⟨w,m⟩ := sur z
  let u : ↥(p ⁻¹' {z}) := ⟨w,m⟩
  have inj : Function.Injective (h.monodromyPerm z) := by
    apply (injective_iff_map_eq_one _).mpr
    intro γ k
    have r : γ ∈ (FundamentalGroup.mapOfEq ⟨p,h.continuous⟩ u.property).range := by
      refine ⟨.of ((h.liftPathQuotient γ.asHom u).cast rfl congr(($k.symm u).val)), ?_⟩
      rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.map_cast,
        IsCoveringMap.map_liftPathQuotient]
      aesop
    obtain ⟨δ,rfl⟩ := r
    rw [Subsingleton.elim δ 1,map_one]
  have fi : Infinite ↥(p ⁻¹' {z}) := by
    by_contra! fin
    have := Finite.of_injective _ inj
    exact _root_.not_finite (FundamentalGroup Z z)
  let : NoncompactSpace E := by
    constructor
    intro k
    have : CompactSpace E := ⟨k⟩
    have : CompactSpace ↥(p ⁻¹' {z}) :=
      isCompact_iff_compactSpace.mp (isClosed_singleton.preimage h.continuous).isCompact
    have := (h z).discreteTopology_fiber
    have : Finite ↥(p ⁻¹' {z}) := finite_of_compact_of_discrete
    exact _root_.not_finite ↥(p ⁻¹' {z})
  exact ⟨inferInstance,z,fi⟩

lemma compact_lift_picard [T2Space Z] [ConnectedSpace Z] [SecondCountableTopology Z]
    (inf : ∃ z, Infinite (FundamentalGroup Z z)) {f : ℂ → Z}
    (d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {b : Z} (avoid : ∀ z, f z ≠ b)
    (x y : ℂ) : f x = f y := by
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  let : ChartedSpace Plane Z := ChartedSpace.comp Plane ℂ Z
  obtain ⟨E,t,s,c,_,sc,p,h,sur⟩ := Epstein.exists_countable_universal Z
  let := liftAtlas h
  let := lift_manifold h
  obtain ⟨_,z,fi⟩ := universal_large h sur inf
  have : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace ℂ Z
  have : PathConnectedSpace Z := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨δ⟩ := PathConnectedSpace.joined z b
  have ib := Infinite.of_injective _ (h.monodromy_bijective (.mk δ)).injective
  obtain ⟨v₁,v₂,n⟩ := exists_pair_ne ↥(p ⁻¹' {b})
  obtain ⟨w₀,r⟩ := sur (f 0)
  obtain ⟨g,⟨_,q⟩,_⟩ := h.existsUnique_continuousMap_lifts
    (⟨f,d.continuous⟩ : C(ℂ,Z)) 0 w₀ r
  change p ∘ g = f at q
  have dg := lift_entire h g.continuous (q.symm ▸ d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (p ∘ g))
  have ng (v : ↥(p ⁻¹' {b})) (t) : g t ≠ v.val := fun e =>
    avoid t ((congrFun q t).symm.trans ((congrArg p e).trans v.property))
  rw [←q]
  apply congrArg p
  rcases noncompact_uniformization w₀ with ⟨F,l,_⟩|⟨F,l,_⟩
  · apply F.injective
    exact picard_two (hol_entire l dg) (show F v₁.val ≠ F v₂.val from
      fun e => n (Subtype.ext (F.injective e))) (fun t h => ng v₁ t (F.injective h))
      (fun t h => ng v₂ t (F.injective h)) x y
  apply F.injective
  apply Subtype.ext
  exact (hol_entire l dg).apply_eq_apply_of_bounded
    (isBounded_ball.subset (range_subset_iff.mpr fun w => (F (g w)).property)) x y

section
variable {S : Type} [TopologicalSpace S]

set_option backward.isDefEq.respectTransparency.types false in
omit [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] in
lemma pi_infinite {g : ℕ} (pos : 0 < g) (gen : HasTopologicalGenus S g)
    (H : S ≃ₜ Z) : ∃ z, Infinite (FundamentalGroup Z z) := by
  obtain ⟨a,⟨j⟩⟩ := gen
  have tr : Infinite (FundamentalGroup S a) := by
    let k : Fin (2*g) := ⟨0,by omega⟩
    have : Infinite (Multiplicative (Fin (2*g) → ℤ)) := Infinite.of_injective
      (fun n : ℤ => Multiplicative.ofAdd (fun _ : Fin (2*g) => n))
      (fun _ _ e => congrFun (Multiplicative.ofAdd.injective e) k)
    exact Infinite.of_surjective _ (j.surjective.comp (Group.Abelianization.surjective_of _))
  refine ⟨H a,Infinite.of_injective (FundamentalGroup.map H.toContinuousMap a) ?_⟩
  have u (γ : FundamentalGroup S a) :
      FundamentalGroup.mapOfEq H.symm.toContinuousMap (H.symm_apply_apply a)
        (FundamentalGroup.map H.toContinuousMap a γ) = γ := by
    rw [FundamentalGroup.mapOfEq_apply]
    obtain ⟨⟨p⟩⟩ := γ
    have eq : ((p.map H.continuous).map H.symm.continuous).cast (H.symm_apply_apply a).symm (H.symm_apply_apply a).symm = p := by
      ext t
      exact H.symm_apply_apply _
    exact congrArg (fun w => (.of (Path.Homotopic.Quotient.mk w) : FundamentalGroup S a)) eq
  exact Function.LeftInverse.injective u

variable [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
    [OrientedSurface S] {P : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic MarkedRiemannSurface.hausdorff MarkedRiemannSurface.connected
  MarkedRiemannSurface.secondCountable UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic

theorem negative_open [CompactSpace S] (fin : P.Finite) (M : MarkedRiemannSurface S P)
    (ne : P.Nonempty) (neg : FiniteType.Negative S P) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧ Nonempty (Cover A.X) := by
  obtain ⟨A,c,a⟩ := finite_models fin M
  refine ⟨A,c,?_⟩
  rcases a with ⟨e,_⟩|⟨q,h,_,d⟩|r
  · exact (ne.ne_empty e).elim
  · let F := M.f ∘ (fun z : A.X => (A.mark z).val) ∘ q
    have df : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := c.comp d
    have om (p) (hp : p ∈ P) (w) : F w ≠ M.f p :=
      fun e => (A.mark (q w)).property ((show p = (A.mark (q w)).val from (M.f.injective e).symm) ▸ hp)
    have nc : ¬ ∀ x y, F x = F y := by
      intro eq
      obtain ⟨U,o,m,i⟩ := h.isLocalHomeomorph.isLocallyInjective 0
      obtain ⟨w,hw,n⟩ := (infinite_of_mem_nhds 0 (o.mem_nhds m)).exists_notMem_finite (finite_singleton 0)
      exact n (i hw m (A.mark.injective (Subtype.ext (M.f.injective (eq w 0)))))
    have sp (s : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0) (k : 3 ≤ P.ncard) : False := by
      obtain ⟨x,y,z,u,v,w,xy,xz,yz⟩ := (two_lt_ncard_iff fin).mp k
      obtain ⟨T,t,_⟩ := sphere_model M s
      apply nc
      intro i j
      apply T.injective
      exact sphere_picard (t.comp df) (T.injective.ne (M.f.injective.ne xy))
        (T.injective.ne (M.f.injective.ne xz)) (T.injective.ne (M.f.injective.ne yz))
        (fun a => T.injective.ne (om x u a)) (fun a => T.injective.ne (om y v a))
        (fun a => T.injective.ne (om z w a)) i j
    rcases neg with ⟨s,k⟩|⟨g,s,k⟩
    · exact (sp (.inl s) k).elim
    by_cases g0 : g = 0
    · subst g
      unfold IsHyperbolicType at k
      exact (sp (.inr s) (by omega)).elim
    obtain ⟨x,m⟩ := ne
    exact (nc (compact_lift_picard (pi_infinite (by omega) s M.f) df (om x m))).elim
  exact r
end
end Uniformization.Perron
