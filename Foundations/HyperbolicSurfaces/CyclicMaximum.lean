/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.EssentialHomotopy
public import Foundations.HyperbolicSurfaces.Representatives.PeripheralHeight
public import Foundations.HyperbolicSurfaces.Collar.CollarCuts
public import Foundations.RiemannSurfaces.Uniformization
@[expose] public section
open HyperbolicSurface.Representatives

/-! # Uniformization of one marked surface and the cyclic height formula

The geometric input concerns a single surface. It contains no length or
extremal assertion, no forgetful map and no comparison between covers. -/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface
open Collar Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P Q : Set S}

structure Punctured (P : Set S) where
  X : Type
  [topology : TopologicalSpace X]
  [hausdorff : T2Space X]
  [charted : ChartedSpace ℂ X]
  [analytic : IsManifold 𝓘(ℂ) ω X]
  cover : Cover X
  mark : X ≃ₜ ↥(Pᶜ)
  straightens : ∀ C, Surface.FiniteType.Essential P C → ∃ g : ClosedGeodesic cover,
    g.Simple ∧ CurveIsotopic P C ((fun p => (mark p).val) '' g.trace)

attribute [local instance] Punctured.topology Punctured.hausdorff
  Punctured.charted Punctured.analytic
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.hausdorff
  MarkedRiemannSurface.charted MarkedRiemannSurface.analytic

namespace Punctured
variable (A : Punctured P)
def coord (z : A.X) : S := (A.mark z).val
def trace (g : ClosedGeodesic A.cover) : Set S := A.coord '' g.trace
def route (g : ClosedGeodesic A.cover) (t : ℝ) : S := A.coord (g.path (g.length*t))
def Conformal (M : MarkedRiemannSurface S P) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M.f ∘ A.coord)

omit [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
theorem embedding (fin : P.Finite) : Topology.IsOpenEmbedding A.coord :=
  fin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp A.mark.isOpenEmbedding

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
theorem cont : Continuous A.coord := continuous_subtypeVal.comp A.mark.continuous

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
theorem inj : Injective A.coord := Subtype.val_injective.comp A.mark.injective

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
theorem avoid (z : A.X) : A.coord z ∉ P := (A.mark z).property

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
theorem route_range (g : ClosedGeodesic A.cover) : range (A.route g) = A.trace g := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨g.length*t,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t/g.length,by rw [route,mul_div_cancel₀ _ g.pos.ne']⟩

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
theorem simple (g : ClosedGeodesic A.cover) (hg : g.Simple) : Simple (A.route g) := by
  have c : Continuous g.path := A.cover.covering.continuous.comp
    (g.liftLine.continuous.subtype_mk g.liftLine.upper)
  refine ⟨A.cont.comp (c.comp (continuous_const.mul continuous_id)),?_,?_⟩
  · intro t
    unfold route
    rw [mul_add,mul_one]
    exact congrArg A.coord (g.periodic _)
  · intro s t eq
    have e : g.path (g.length*s) = g.path (g.length*t) := A.inj eq
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico g.pos (g.length*s) 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico g.pos (g.length*t) 0
    rw [zero_add] at hm hn
    have per : Periodic g.path g.length := g.periodic
    have h := hg hm hn ((per.sub_zsmul_eq m).trans (e.trans (per.sub_zsmul_eq n).symm))
    rw [zsmul_eq_mul,zsmul_eq_mul] at h
    refine ⟨m-n,mul_left_cancel₀ g.pos.ne' ?_⟩
    rw [Int.cast_sub]
    linear_combination h

end Punctured

attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

/-- Geodesic straightening is a hypothesis of the auxiliary results
on arbitrary topological surfaces. The sphere case is proved separately.
There is no choice of a preferred conformal structure in this property. -/
class HasStraightening (S : Type) [TopologicalSpace S] : Prop where
  straightens : ∀ {P : Set S}, P.Finite → ∀ (A : UniformizedSurface P) (D : Cover A.X),
    ∀ C, Surface.FiniteType.Essential P C → ∃ g : ClosedGeodesic D,
      g.Simple ∧ CurveIsotopic P C ((fun p => (A.mark p).val) '' g.trace)

/-- Construct the original punctured model by combining pure
hyperbolic uniformization with a proof of geodesic straightening. -/
theorem External.finite_uniformization [HasStraightening S] [CompactSpace S]
    (fin : P.Finite) (neg : Surface.FiniteType.Negative S P) (M : MarkedRiemannSurface S P) :
    ∃ A : Punctured P, A.Conformal M := by
  obtain ⟨A, hA, ⟨D⟩⟩ := External.hyperbolic_uniformization fin neg M
  let B : Punctured P :=
    { X := A.X, cover := D, mark := A.mark,
      straightens := HasStraightening.straightens fin A D }
  exact ⟨B, hA⟩

namespace Punctured
variable {M N : MarkedRiemannSurface S P} (A : Punctured P)

/-- An embedded real core can be reparametrized to represent a prescribed
traversal. A reversal of the core is realized by z ↦ -z on the strip. -/
theorem parametrize {C : Set S} (hC : Disjoint C P) (e : Circle ≃ₜ C)
    {m : ℝ} (r : RepresentsCylinder M C false m) :
    LoopCylinder M (traverse e) m := by
  obtain ⟨pos,u,hol,av,per,one,iso,_⟩ := r
  let v : ℝ → S := fun t => M.f.symm (u t)
  have simpV : Simple v := by
    refine ⟨M.f.symm.continuous.comp (hol.continuousOn.comp_continuous
      Complex.continuous_ofReal (fun t => Strip.real pos _)),?_,?_⟩
    · intro t
      unfold v
      rw [Complex.ofReal_add,Complex.ofReal_one,per _ (Strip.real pos t)]
    · exact fun s t eq => one s t (M.f.symm.injective eq)
  have no (t : ℝ) : walk e t ∉ P := disjoint_left.mp hC (e _).property
  obtain ⟨a,sign,H,avoid,loop,first,last⟩ := of_iso (walk_simple e) simpV no
    (by rw [walk_range]; exact iso)
  have endpt (s : I) : M.f (H (1,s)) = u (↑(a * (s:ℝ)) : ℂ) := by
    rw [last]
    exact M.f.apply_symm_apply _
  rcases sign with rfl|rfl
  · refine ⟨pos,u,hol,av,per,H,avoid,loop,first,?_⟩
    intro s
    simpa using endpt s
  · have neg {z : ℂ} (hz : z ∈ strip m) : -z ∈ strip m := by
      simpa [strip] using hz
    refine ⟨pos,fun z => u (-z),hol.comp ((differentiable_neg.mdifferentiable).mdifferentiableOn)
      (fun z hz => neg hz),fun z hz => av _ (neg hz),?_,H,avoid,loop,first,?_⟩
    · intro z hz
      have hh := per _ (neg (show z+1 ∈ strip m from by simpa [strip] using hz))
      rwa [show -(z+1)+1 = -z by ring,eq_comm] at hh
    · intro s
      simpa using endpt s

/-- Transport a test strip into a fixed conformal representative, keeping
the marking up to isotopy and the resulting free class. -/
theorem transport {C : Set S} (hC : Disjoint C P) (e : Circle ≃ₜ C)
    (same : TeichmullerSpace.mk N = TeichmullerSpace.mk M)
    {m : ℝ} (r : LoopCylinder N (traverse e) m) :
    ∃ u : ℂ → M.X, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m) ∧
      (∀ z ∈ Strip m, M.f.symm (u z) ∉ P) ∧ (∀ z ∈ Strip m, u (z + 1) = u z) ∧
      Free P (fun t : ℝ => M.f.symm (u t)) (walk e) := by
  obtain ⟨a,da,_,iso⟩ := TeichmullerSpace.mk_eq_mk.mp same
  obtain ⟨_,u,du,av,per,H,avoid,loop,first,last⟩ := r
  let b := (N.f.trans a).trans M.f.symm
  have rel : SurfaceIsotopicRel b.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
    have h := iso.postcomp M.f.symm
    rwa [show M.f.symm.toContinuousMap.comp M.f.toContinuousMap =
      (Homeomorph.refl S).toContinuousMap from by ext; exact M.f.symm_apply_apply _] at h
  have fix : b '' P = P := rel.image_marking (by simp)
  have safe (s) (hs : s ∉ P) : b s ∉ P := by
    rwa [← fix,b.injective.mem_set_image]
  refine ⟨a ∘ u,da.comp_mdifferentiableOn du,?_,fun z hz => congrArg a (per z hz),?_⟩
  · intro z hz
    have h : N.f.symm (u z) ∉ P := fun hz' => av z hz ⟨_,hz',N.f.apply_symm_apply _⟩
    have e := safe _ h
    simpa only [b,Homeomorph.trans_apply,N.f.apply_symm_apply,Function.comp_apply] using e
  have sb : Simple (b ∘ walk e) :=
    ⟨b.continuous.comp (walk_simple e).cont,fun t => congrArg b ((walk_simple e).period t),
      fun _ _ ht => (walk_simple e).inj _ _ (b.injective ht)⟩
  have h₁ : Free P (fun t : ℝ => M.f.symm (a (u t))) (b ∘ walk e) := by
    let L : ContinuousMap (I × I) S :=
      ⟨fun z => b (H (σ z.1,z.2)), b.continuous.comp (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩
    refine ⟨1,Or.inl rfl,L,fun _ => safe _ (avoid _),fun t => congrArg b (loop _),?_,?_⟩
    · intro s
      change b (H (σ 0,s)) = _
      rw [unitInterval.symm_zero]
      exact congrArg (M.f.symm ∘ a) (last s)
    · intro s
      change b (H (σ 1,s)) = _
      rw [unitInterval.symm_one,first,one_mul]
      rfl
  have h₂ := of_iso sb (walk_simple e)
    (fun t => safe _ (disjoint_left.mp hC (e _).property)) (P := P) (by
      rw [Set.range_comp]
      simpa using CurveIsotopic.change_marking rel
        (show (Homeomorph.refl S) '' P = P by simp) (range (walk e)))
  exact h₁.trans h₂ sb.period (walk_simple e).period

/-- The boundary lift winds exactly once, including when the two simple
core parametrizations have opposite orientations. -/
theorem bound (fin : P.Finite) (ha : A.Conformal M) (g : ClosedGeodesic A.cover)
    {H : ℝ} (B : StripCover A.X H) (core : ∀ t : ℝ, B.p t = g.path (g.length*t))
    {m : ℝ} (pos : 0 < m) (u : ℂ → M.X)
    (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (Strip m))
    (av : ∀ z ∈ Strip m, M.f.symm (u z) ∉ P)
    (per : ∀ z ∈ Strip m, u (z + 1) = u z)
    (same : Free P (fun t : ℝ => M.f.symm (u t)) (A.route g)) : m ≤ H := by
  classical
  have into (z) (hz : z ∈ Strip m) : ∃ p, M.f (A.coord p) = u z := by
    refine ⟨A.mark.symm ⟨_,av z hz⟩,?_⟩
    unfold coord
    rw [A.mark.apply_symm_apply]
    exact M.f.apply_symm_apply _
  let v (z : ℂ) : A.X := if h : z ∈ Strip m then (into z h).choose else g.path 0
  have eq (z) (hz : z ∈ Strip m) : M.f (A.coord (v z)) = u z := by
    unfold v
    rw [dite_eq_left hz]
    exact (into z hz).choose_spec
  have hv := holomorphic_lift_on (M.f.isOpenEmbedding.comp (A.embedding fin)) ha
    (Strip.isOpen m) hol (g := v) eq
  have pv (z) (hz : z ∈ Strip m) : v (z+1) = v z := by
    apply A.inj
    apply M.f.injective
    rw [eq _ (by simpa using Strip.add_int hz 1),eq _ hz,per z hz]
  obtain ⟨a,sign,L,avoid,loop,first,last⟩ := same
  let F : ContinuousMap (I × I) A.X :=
    ⟨fun z => A.mark.symm ⟨L (σ z.1,z.2),avoid _⟩, A.mark.symm.continuous.comp
      ((L.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _)⟩
  have E (t s : I) : A.coord (F (t,s)) = L (σ t,s) :=
    congrArg Subtype.val (A.mark.apply_symm_apply _)
  let α : ContinuousMap I (Strip H) :=
    ⟨fun s => ⟨↑(a * (s:ℝ)), Strip.real B.pos _⟩, by fun_prop⟩
  have base (s) : F (0,s) = B.p (α s) := by
    apply A.inj
    rw [E,unitInterval.symm_zero,last]
    exact congrArg A.coord (core _).symm
  obtain ⟨k,sk,eqk⟩ : ∃ k : ℤ, (k=1 ∨ k= -1) ∧ a = k := by
    rcases sign with rfl|rfl
    · exact ⟨1,Or.inl rfl,by simp⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩
  have step : α 1 = StripCover.shift k (α 0) := by
    apply Subtype.ext
    simp [α,StripCover.shift,eqk]
  obtain ⟨β,line,rule⟩ := B.move_loop F (fun t => A.inj
    (by rw [E,E,loop])) α base step
  have endpt (s : I) : B.p (β s) = v (s:ℝ) := by
    apply A.inj
    rw [line,E,unitInterval.symm_one,first]
    exact M.f.symm_apply_eq.mpr (eq _ (Strip.real pos _)).symm
  obtain ⟨w,hw,_,pw,dw⟩ := B.lift_strip pos v hv pv β endpt rule
  exact (StripEstimate.compare pos B.pos w hw dw k sk pw).1

/-- The cyclic strip is a witness with an embedded real core, and no
periodic holomorphic strip with the same free class has greater height. -/
theorem maximal (fin : P.Finite) (ha : A.Conformal M) {C : Set S}
    (hc : Disjoint C P) (e : Circle ≃ₜ C) (g : ClosedGeodesic A.cover)
    (hg : g.Simple) (iso : CurveIsotopic P C (A.trace g)) :
    ∃ H : ℝ, 0 < H ∧ 2*g.length*H = Real.pi ∧
      IsGreatest (loopHeights (TeichmullerSpace.mk M) (traverse e)) H ∧
      IsGreatest {k : ℝ | ∃ N : MarkedRiemannSurface S P,
        TeichmullerSpace.mk N = TeichmullerSpace.mk M ∧ RepresentsCylinder N C false k} H := by
  obtain ⟨H,B,sc,core⟩ := External.cyclic_strip inferInstance inferInstance g
  have existsCyl : RepresentsCylinder M C false H := by
    refine ⟨B.pos,(M.f ∘ A.coord) ∘ B.p,
      MDifferentiable.comp_mdifferentiableOn ha B.holomorphic,?_,?_,?_,?_,by simp⟩
    · exact fun z _ => fun ⟨p,hp,eq⟩ => A.avoid _ (M.f.injective eq ▸ hp)
    · intro z hz
      exact congrArg (M.f ∘ A.coord) (by simpa using B.period z hz 1)
    · intro s t eq
      have st : B.p s = B.p t := A.inj (M.f.injective eq)
      rw [core,core] at st
      exact (A.simple g hg).inj s t (congrArg A.coord st)
    · simp only [Function.comp_apply,Homeomorph.symm_apply_apply,core]
      rw [← A.route_range] at iso
      exact iso
  have upper : ∀ m ∈ loopHeights (TeichmullerSpace.mk M) (traverse e), m ≤ H := by
    rintro m ⟨N,same,r⟩
    obtain ⟨u,hol,av,per,eq⟩ := transport hc e same r
    have h := of_iso (walk_simple e) (A.simple g hg)
      (P := P) (fun _ => disjoint_left.mp hc (e _).property)
      (by rw [walk_range, A.route_range]; exact iso)
    exact A.bound fin ha g B core r.1 u hol av per
      (eq.trans h (walk_simple e).period (A.simple g hg).period)
  refine ⟨H,B.pos,sc,⟨⟨M,rfl,parametrize hc e existsCyl⟩,fun {m} hm => upper m hm⟩,
    ⟨M,rfl,existsCyl⟩,?_⟩
  rintro m ⟨N,same,r⟩
  exact upper m ⟨N,same,parametrize hc e r⟩

/-- A nonessential simple loop can be realized on strips of unbounded
height. The upper bound for a single free class therefore forces every
simple representative of a closed geodesic to be essential. -/
theorem essential_of_free (fin : P.Finite) (ha : A.Conformal M)
    (g : ClosedGeodesic A.cover) (hg : g.Simple) {f : ℝ → S}
    (hf : Simple f) (same : Free P f (A.route g)) : Surface.FiniteType.Essential P (range f) := by
  by_contra bad
  obtain ⟨H,B,_,core⟩ := External.cyclic_strip inferInstance inferInstance g
  have pos := add_pos B.pos zero_lt_one
  obtain ⟨u,hol,av,per,free⟩ := HyperbolicSurface.Representatives.peripheral_heights fin M f hf
    (same.avoid hf.period) bad pos
  exact (lt_add_one H).not_ge (A.bound fin ha g B core pos u hol av per
    (free.trans same hf.period (A.simple g hg).period))

theorem essential (fin : P.Finite) (ha : A.Conformal M)
    (g : ClosedGeodesic A.cover) (hg : g.Simple) : Surface.FiniteType.Essential P (A.trace g) := by
  rw [← A.route_range]
  exact A.essential_of_free fin ha g hg (A.simple g hg)
    (of_iso (A.simple g hg) (A.simple g hg) (fun _ => A.avoid _) (CurveIsotopic.refl _ _))

/-- Curvature −4 normalization, with no restriction on the reference genus. -/
theorem length_eq (fin : P.Finite) (ha : A.Conformal M)
    (g : ClosedGeodesic A.cover) (hg : g.Simple) :
    geodesicLength (TeichmullerSpace.mk M) (A.trace g) = g.length := by
  have hc := A.essential fin ha g hg
  obtain ⟨H,pos,scale,_,top⟩ := A.maximal fin ha hc.2.1 hc.1.some.symm g hg (CurveIsotopic.refl _ _)
  rw [geodesicLength,cylinderHeight,top.csSup_eq,div_eq_iff (by positivity : 2*H ≠ 0)]
  linarith

/-- Specialize to the legacy two-sided marked-sphere curve predicate. -/
def model (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) (fin : P.Finite) (ha : A.Conformal M) : GeodesicModel (TeichmullerSpace.mk M) where
  X := A.X
  cover := A.cover
  mark := A.mark
  straightens := fun C h => A.straightens C ((Surface.FiniteType.essential_sphere sphere).mpr h)
  realizes := fun g hg => ⟨(Surface.FiniteType.essential_sphere sphere).mp (A.essential fin ha g hg),
      A.length_eq fin ha g hg⟩

end Punctured

/-- Both tests for a cyclic annulus have an attained common maximum. -/
theorem _root_.Surface.FiniteType.simple_cyclic_cover [HasStraightening S] [CompactSpace S]
    (fin : P.Finite) (neg : Surface.FiniteType.Negative S P) {C : Set S} (hc : Surface.FiniteType.Essential P C)
    (e : Circle ≃ₜ C) (x : TeichmullerSpace S P) :
    ∃ h : ℝ, 0 < h ∧ IsGreatest (loopHeights x (traverse e)) h ∧
      IsGreatest {k : ℝ | ∃ M : MarkedRiemannSurface S P,
        TeichmullerSpace.mk M = x ∧ RepresentsCylinder M C false k} h := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨A,ha⟩ := External.finite_uniformization fin neg M
  obtain ⟨g,hg,iso⟩ := A.straightens _ hc
  obtain ⟨H,pos,_,loop,top⟩ := A.maximal fin ha hc.2.1 e g hg iso
  exact ⟨H,pos,loop,top⟩

end Surface
end
