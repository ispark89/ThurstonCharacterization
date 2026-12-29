/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.CyclicMaximum
public import Foundations.HyperbolicSurfaces.CoveringLines
public import Foundations.HyperbolicSurfaces.Periods

@[expose] public section
open HyperbolicSurface.Representatives
/-! # Geodesics on finite-type surfaces and filling punctures

Use a conformal uniformization on each of two puncture sets. A simple
loop homotopic to a geodesic after filling is still essential there,
by the cyclic height obstruction. This identifies the relevant isotopy
class without a genus-zero separation argument.
-/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface
open Collar Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P Q : Set S}

attribute [local instance] Punctured.topology Punctured.hausdorff Punctured.charted Punctured.analytic
  MarkedRiemannSurface.topology MarkedRiemannSurface.hausdorff MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic

namespace Punctured
variable {M : MarkedRiemannSurface S P} (A : Punctured P)

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
  [OrientedSurface S] in
/-- Translate a free class between the uniformizing surface and the reference surface. -/
theorem class_iff (B : Punctured Q) {j : B.X → A.X}
    (mark : ∀ z, A.coord (j z) = B.coord z)
    (g : ClosedGeodesic A.cover) (h : ClosedGeodesic B.cover) :
    ClassImage j g h ↔ Free P (A.route g) (B.route h) := by
  constructor
  · rintro ⟨ε,sign,H,loop,start,last⟩
    have cont : Continuous A.coord := continuous_subtypeVal.comp A.mark.continuous
    refine ⟨ε,sign,⟨A.coord ∘ H,cont.comp H.continuous⟩,fun _ => (A.mark _).property,
      fun t => congrArg A.coord (loop t),fun s => congrArg A.coord (start s),?_⟩
    intro s
    change A.coord (H (1,s)) = B.coord (h.path (h.length * (ε * (s:ℝ))))
    rw [last,mark,mul_comm ε h.length,mul_assoc]
  · rintro ⟨ε,sign,H,av,loop,start,last⟩
    let L : ContinuousMap (I × I) A.X :=
      ⟨fun z => A.mark.symm ⟨H z,av z⟩,A.mark.symm.continuous.comp (H.continuous.subtype_mk _)⟩
    have inj : Injective A.coord := Subtype.val_injective.comp A.mark.injective
    have e (z) : A.coord (L z) = H z := congrArg Subtype.val (A.mark.apply_symm_apply _)
    refine ⟨ε,sign,L,fun t => inj ((e _).trans ((loop t).trans (e _).symm)),
      fun s => inj ((e _).trans (start s)),?_⟩
    intro s
    apply inj
    rw [e,last,mark,mul_comm ε h.length,mul_assoc]
    rfl


omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
  [OrientedSurface S] in
/-- Uniqueness is equality of images, independent of orientation and basepoint. -/
theorem unique_trace (g h : ClosedGeodesic A.cover) (free : Free P (A.route g) (A.route h)) :
    A.trace g = A.trace h := by
  have cl := (A.class_iff A (j := id) (fun _ => rfl) g h).mpr free
  exact congrArg (Set.image A.coord) (External.geodesic_unique inferInstance inferInstance g h cl)

/-- Existence and uniqueness for the image of a simple closed geodesic
in the marked isotopy class, together with the cyclic length formula. -/
theorem straightening (fin : P.Finite) (ha : A.Conformal M)
    {C : Set S} (hc : Surface.FiniteType.Essential P C) :
    ∃ g : ClosedGeodesic A.cover, g.Simple ∧ CurveIsotopic P C (A.trace g) ∧
      geodesicLength (TeichmullerSpace.mk M) C = g.length ∧
      ∀ h : ClosedGeodesic A.cover, h.Simple → CurveIsotopic P C (A.trace h) →
        A.trace h = A.trace g := by
  obtain ⟨g,hg,ig⟩ := A.straightens _ hc
  refine ⟨g,hg,ig,(isotopic_length ig _).trans (A.length_eq fin ha g hg),?_⟩
  intro h hh ih
  apply A.unique_trace
  apply of_iso (A.simple h hh) (A.simple g hg) (fun _ => A.avoid _)
  rw [A.route_range,A.route_range]
  exact ih.symm.trans ig

/-- An embedded loop freely homotopic to a simple geodesic is ambient
isotopic to that geodesic relative to the punctures. -/
theorem isotopic_of_free (fin : P.Finite) (ha : A.Conformal M)
    (g : ClosedGeodesic A.cover) (hg : g.Simple) {f : ℝ → S}
    (hf : Simple f) (free : Free P (A.route g) f) :
    CurveIsotopic P (A.trace g) (range f) := by
  have he := A.essential_of_free fin ha g hg hf (free.symm (A.simple g hg).period hf.period)
  obtain ⟨k,hk,iso⟩ := A.straightens _ he
  have fg := of_iso hf (A.simple k hk) (P := P)
    (fun t => Set.disjoint_left.mp he.2.1 (mem_range_self t))
    (by rw [A.route_range]; exact iso)
  rw [A.unique_trace g k (free.trans fg hf.period (A.simple k hk).period)]
  exact iso.symm

end Punctured

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
  [OrientedSurface S] in
/-- The Euler test is monotone under adding finitely many punctures. -/
theorem _root_.Surface.FiniteType.Negative.more_marks (neg : Surface.FiniteType.Negative S P) (sub : P ⊆ Q) (fin : Q.Finite) :
    Surface.FiniteType.Negative S Q := by
  have le := ncard_le_ncard sub fin
  rcases neg with ⟨s,h⟩|⟨g,gen,h⟩
  · exact Or.inl ⟨s,h.trans le⟩
  · exact Or.inr ⟨g,gen,lt_of_lt_of_le h (Nat.add_le_add_left le _)⟩

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
  [OrientedSurface S] in
/-- A new marked point away from an essential curve cannot make it
inessential. Any isotopy shrinking the curve would work with fewer labels. -/
theorem _root_.Surface.FiniteType.Essential.more_marks {C : Set S} (hc : Surface.FiniteType.Essential P C)
    (sub : P ⊆ Q) (av : Disjoint C Q) : Surface.FiniteType.Essential Q C := by
  by_cases hs : Nonempty (S ≃ₜ OnePoint ℂ)
  · apply (Surface.FiniteType.essential_sphere hs).mpr
    refine ⟨hc.1,av,fun x hx => ?_⟩
    obtain ⟨a,ha,b,hb,ne,ma,mb⟩ := ((Surface.FiniteType.essential_sphere hs).mp hc).2.2 x hx
    exact ⟨a,sub ha,b,sub hb,ne,ma,mb⟩
  apply (Surface.FiniteType.essential_other hs).mpr
  refine ⟨hc.1,av,?_⟩
  rintro ⟨p,hp⟩
  apply ((Surface.FiniteType.essential_other hs).mp hc).2.2
  refine ⟨p,fun V hv => ?_⟩
  obtain ⟨u,iso,sm⟩ := hp V hv
  exact ⟨u,iso.mono sub,sm⟩

/-- Equality of the two length conventions, with positivity for every
essential simple class on every hyperbolic surface of finite type. -/
theorem _root_.Surface.FiniteType.length_positive [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Surface.FiniteType.Negative S P)
    {C : Set S} (hc : Surface.FiniteType.Essential P C) (e : Circle ≃ₜ C) (x : TeichmullerSpace S P) :
    0 < geodesicLength x C ∧ loopLength x (traverse e) = geodesicLength x C := by
  obtain ⟨h,hp,loop,top⟩ := Surface.FiniteType.simple_cyclic_cover fin neg hc e x
  rw [loopLength,geodesicLength,cylinderHeight,loop.csSup_eq,top.csSup_eq]
  exact ⟨by positivity,rfl⟩

/-- In two markings on the very same compact surface, filling is just
inclusion of the corresponding punctured open subsets. -/
theorem filling_inclusion (M : MarkedRiemannSurface S Q)
    (fin : Q.Finite) (sub : P ⊆ Q)
    (A : Punctured P) (B : Punctured Q)
    (ca : A.Conformal (M.remark P)) (cb : B.Conformal M) :
    ∃ (R : Finset A.X) (j : Filling B.X R), ∀ z, A.coord (j.incl z) = B.coord z := by
  classical
  let i : B.X → A.X := fun z => A.mark.symm ⟨B.coord z,fun t => B.avoid z (sub t)⟩
  have eq (z : B.X) : A.coord (i z) = B.coord z := congrArg Subtype.val (A.mark.apply_symm_apply _)
  have op : Topology.IsOpenEmbedding i := by
    apply (Topology.IsOpenEmbedding.of_comp_iff i (A.embedding (fin.subset sub))).mp
    rw [show A.coord ∘ i = B.coord from funext eq]
    exact B.embedding fin
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i := by
    apply mdifferentiableOn_univ.mp
    have da : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M.f ∘ A.coord) := ca
    apply holomorphic_lift_on (M.f.isOpenEmbedding.comp (A.embedding (fin.subset sub))) da
      isOpen_univ (MDifferentiable.mdifferentiableOn cb)
    exact fun z _ => congrArg M.f (eq z)
  let e := fin.preimage (f := A.coord) A.inj.injOn
  have im : range i = (↑e.toFinset : Set A.X)ᶜ := by
    ext p
    rw [mem_compl_iff,Set.Finite.coe_toFinset,mem_preimage]
    constructor
    · rintro ⟨z,rfl⟩
      rw [eq]
      exact B.avoid z
    · intro h
      refine ⟨B.mark.symm ⟨_,h⟩,A.inj ?_⟩
      rw [eq]
      exact congrArg Subtype.val (B.mark.apply_symm_apply _)
  exact ⟨_,⟨i,op,hol,im⟩,eq⟩


/-- In the filled surface the free class correspondence is exactly
relative isotopy of the two traces; either traversal direction is allowed. -/
theorem filling_correspondence (fin : P.Finite) {M : MarkedRiemannSurface S P}
    (A : Punctured P) (B : Punctured Q) (ca : A.Conformal M)
    {R : Finset A.X} (j : Filling B.X R) (mark : ∀ z, A.coord (j.incl z) = B.coord z)
    (g : ClosedGeodesic A.cover) (h : ClosedGeodesic B.cover) (hg : g.Simple) (hh : h.Simple) :
    j.SameClass g h ↔ CurveIsotopic P (A.trace g) (B.trace h) := by
  rw [Filling.SameClass,A.class_iff B mark]
  constructor
  · intro free
    rw [← B.route_range]
    exact A.isotopic_of_free fin ca g hg (B.simple h hh) free
  · intro iso
    exact of_iso (A.simple g hg) (B.simple h hh) (fun _ => A.avoid _)
      (by rwa [A.route_range,B.route_range])

/-- Uniformize both puncture sets in the same marked compactification. -/
theorem _root_.Surface.FiniteType.filling_models [HasStraightening S] [CompactSpace S] (fin : Q.Finite) (neg : Surface.FiniteType.Negative S P)
    (sub : P ⊆ Q) (M : MarkedRiemannSurface S Q) :
    ∃ (A : Punctured P) (B : Punctured Q) (R : Finset A.X) (j : Filling B.X R),
      A.Conformal (M.remark P) ∧ B.Conformal M ∧
      (∀ z, A.coord (j.incl z) = B.coord z) ∧
      ∀ (g : ClosedGeodesic A.cover) (h : ClosedGeodesic B.cover),
        g.Simple → h.Simple → (j.SameClass g h ↔ CurveIsotopic P (A.trace g) (B.trace h)) := by
  obtain ⟨A,ca⟩ := External.finite_uniformization (fin.subset sub) neg (M.remark P)
  obtain ⟨B,cb⟩ := External.finite_uniformization fin (neg.more_marks sub fin) M
  obtain ⟨R,j,mark⟩ := filling_inclusion M fin sub A B ca cb
  exact ⟨A,B,R,j,ca,cb,mark,filling_correspondence (fin.subset sub) A B ca j mark⟩

/-- Filling a nonempty finite set strictly decreases the length of
every simple class that remains essential in the filled surface. -/
theorem _root_.Surface.FiniteType.strict_filling [HasStraightening S] [CompactSpace S] (fin : Q.Finite) (neg : Surface.FiniteType.Negative S P)
    (sub : P ⊂ Q) (x : TeichmullerSpace S Q)
    {D : Set S} (av : Disjoint D Q) (hc : Surface.FiniteType.Essential P D) :
    geodesicLength (TeichmullerSpace.forget sub.1 x) D < geodesicLength x D := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S Q) x
  obtain ⟨A,B,R,j,ca,cb,mark,classes⟩ := Surface.FiniteType.filling_models fin neg sub.1 M
  obtain ⟨g,hg,ig,eg,_⟩ := A.straightening (fin.subset sub.1) ca hc
  obtain ⟨h,hh,ih,eh,_⟩ := B.straightening fin cb (hc.more_marks sub.1 av)
  have same : CurveIsotopic P D (B.trace h) := by
    obtain ⟨u, hu, e⟩ := ih
    exact ⟨u, hu.mono sub.1, e⟩
  have pos : 0 < R.card := by
    obtain ⟨q,hq,hp⟩ := Set.exists_of_ssubset sub
    obtain ⟨p,ep⟩ := A.mark.surjective ⟨q,hp⟩
    have ep' : A.coord p = q := congrArg Subtype.val ep
    apply Finset.card_pos.mpr
    refine ⟨p,?_⟩
    by_contra bad
    have im : p ∈ range j.incl := by rw [j.image];exact bad
    obtain ⟨z,rfl⟩ := im
    rw [mark] at ep'
    exact B.avoid z (ep'.symm ▸ hq)
  have est := filling_strict j pos g h ((classes g h hg hh).mpr (ig.symm.trans same))
  rw [← eg,← eh] at est
  exact est

section Coverings
variable {T : Type} [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T]
  {M : MarkedRiemannSurface S P}

omit [T2Space T] [SecondCountableTopology T] [ConnectedSpace T] [ChartedSpace Plane T]
  [OrientedSurface T] in
/-- Write a holomorphic square in the uniformizing coordinates of the
punctured target. The domain marking is independent of the target genus. -/
theorem Punctured.conformal_lift (A : Punctured P) (ca : A.Conformal M) (fin : P.Finite)
    (f : T → S) {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] (m : Z ≃ₜ ↥((f ⁻¹' P)ᶜ))
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => M.f (f (m z).val))) :
    ∃ u : Z → A.X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u ∧
      ∀ z, A.coord (u z) = f (m z).val := by
  let u : Z → A.X := fun z => A.mark.symm ⟨f (m z).val,(m z).property⟩
  have eq (z) : A.coord (u z) = f (m z).val := congrArg Subtype.val (A.mark.apply_symm_apply _)
  refine ⟨u,mdifferentiableOn_univ.mp ?_,eq⟩
  exact holomorphic_lift_on (M.f.isOpenEmbedding.comp (A.embedding fin)) ca isOpen_univ
    hol.mdifferentiableOn (fun z _ => congrArg M.f (eq z))

/-- Pull back punctures along a finite map between possibly different
compact surfaces. Off the marked set the map is a holomorphic covering.
Each component over a simple geodesic is a simple closed geodesic. Its
projection has the same speed and may go around the image repeatedly.
The length upstairs is the degree on this component times the length
downstairs, with the degree counted in the original marked surfaces. -/
theorem _root_.Surface.FiniteType.covering_geodesics [HasStraightening S] [HasStraightening T] [CompactSpace S] [CompactSpace T]
    (fin : P.Finite) (neg : Surface.FiniteType.Negative S P) (f : T → S)
    (neg' : Surface.FiniteType.Negative T (f ⁻¹' P)) (fib : ∀ p, (f ⁻¹' {p}).Finite)
    (cov : IsCoveringMapOn f Pᶜ) (M : MarkedRiemannSurface S P)
    (N : MarkedRiemannSurface T (f ⁻¹' P))
    (R : N.X → M.X) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R)
    (sq : ∀ z, R (N.f z) = M.f (f z)) :
    ∃ (A : Punctured P) (B : Punctured (f ⁻¹' P)) (u : B.X → A.X),
      A.Conformal M ∧ B.Conformal N ∧ IsCoveringMap u ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u ∧
      (∀ z, A.coord (u z) = f (B.coord z)) ∧
      (∀ (g : ClosedGeodesic A.cover), g.Simple → ∀ y : B.X, u y = g.path 0 →
        ∃ h : ClosedGeodesic B.cover, h.Simple ∧ h.path 0 = y ∧
          h.trace = connectedComponentIn (u ⁻¹' g.trace) y ∧
          (∀ t, u (h.path t) = g.path t) ∧
          geodesicLength (TeichmullerSpace.mk N) (B.trace h) =
            ((B.trace h ∩ f ⁻¹' {A.coord (g.path 0)}).ncard : ℝ) *
            geodesicLength (TeichmullerSpace.mk M) (A.trace g)) ∧
      (∀ h : ClosedGeodesic B.cover, ∃ g : ClosedGeodesic A.cover,
        ∀ t, u (h.path t) = g.path t) := by
  obtain ⟨A,ca⟩ := External.finite_uniformization fin neg M
  have fin' := fin.preimage' (fun p _ => fib p)
  obtain ⟨B,cb⟩ := External.finite_uniformization fin' neg' N
  have d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => M.f (f (B.mark z).val)) := by
    rw [show (fun z => M.f (f (B.mark z).val)) = R ∘ (N.f ∘ B.coord)
      from funext fun z => (sq _).symm]
    exact hol.comp cb
  obtain ⟨u,hu,eq⟩ := A.conformal_lift ca fin f B.mark d
  have cu : IsCoveringMap u := by
    have e : u = A.mark.symm ∘ ((Pᶜ).restrictPreimage f ∘ B.mark) := by
      funext z
      exact A.mark.eq_symm_apply.mpr (Subtype.ext (eq z))
    rw [e]
    exact (cov.isCoveringMap_restrictPreimage.comp_homeomorph B.mark).homeomorph_comp A.mark.symm
  have fu (a : A.X) : (u ⁻¹' {a}).Finite := by
    refine ((fib (A.coord a)).preimage B.inj.injOn).subset ?_
    intro z hz
    exact (eq z).symm.trans (congrArg A.coord (show u z = a from hz))
  refine ⟨A,B,u,ca,cb,cu,hu,eq,?_,fun h => LiftLines.project A.cover cu hu h⟩
  intro g sg y e
  obtain ⟨h,sh,st,ph⟩ := LiftLines.lift B.cover cu hu fu g sg y e
  refine ⟨h,sh,st,?_,ph,?_⟩
  · have c := LiftLines.component cu hu fu g sg h ph id continuous_id injective_id
    rw [Set.image_id,Set.image_id,id_eq,st] at c
    exact c
  · rw [B.length_eq fin' cb h sh,A.length_eq fin ca g sg,
      Punctured.trace,ClosedGeodesic.trace,← Set.range_comp]
    exact period_by_fiber (u := A.coord ∘ g.path) (v := B.coord ∘ h.path) f g.pos h.pos
      (fun t => congrArg A.coord (g.periodic t)) (fun t => congrArg B.coord (h.periodic t))
      (fun _ hs _ ht he => sg hs ht (A.inj he)) (fun _ hs _ ht he => sh hs ht (B.inj he))
      (fun t => (eq _).symm.trans (congrArg A.coord (ph t)))

end Coverings
end Surface
end
