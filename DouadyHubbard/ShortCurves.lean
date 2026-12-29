/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Gap
public import Foundations.HyperbolicSurfaces.Periods
public import Foundations.TeichmullerSpaces.IterationBasics

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-! # Short lifts and stability in DH Proposition 8.1(a)

At the full inverse-image marking, even a component that later
becomes peripheral contributes to the length formula.
-/
open Surface Thurston Set
noncomputable section
namespace DouadyHubbard
open Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} (F : ThurstonMap S)
local instance metricShortCurves : MetricSpace (TeichmullerSpace S F.P) := teichMetric F

open scoped Manifold ContDiff
open Collar

attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic

/-- The full pullback graph gives the holomorphic square to which the
classical covering theorem applies. -/
theorem full_models (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P) :
    ∃ (A : GeodesicModel x) (B : GeodesicModel (F.fullPullback x)), A.Compatible F.f B := by
  obtain ⟨M, N, hM, hN, h⟩ := (F.full_graph x _).mpr rfl
  have t := External.covering_geodesics F.sphere F.pcf hp F.f
    (map_onto F) F.fiber_finite F.covering_off_P M N h
  rw [← hN, ← hM]
  exact t

omit [CompactSpace S] in
/-- Count the omitted points by the reference markings, even when some
of the punctures have the same image under the original branched cover. -/
theorem deleted_count {Q : Set S} (fin : Q.Finite) (sub : P ⊆ Q)
    {x : TeichmullerSpace S Q} {y : TeichmullerSpace S P}
    (A : GeodesicModel y) (B : GeodesicModel x)
    {R : Finset A.X} (j : Filling B.X R) (mark : ∀ z, A.coord (j.incl z) = B.coord z) :
    R.card + P.ncard = Q.ncard := by
  have inj : Function.Injective A.coord := Subtype.val_injective.comp A.mark.injective
  have im : A.coord '' (↑R : Set A.X) = Q \ P := by
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, (A.mark a).property⟩
      by_contra hq
      obtain ⟨z, hz⟩ := B.mark.surjective ⟨A.coord a, hq⟩
      have h : a ∈ range j.incl := ⟨z, inj ((mark z).trans (congrArg Subtype.val hz))⟩
      rw [j.image] at h
      exact h ha
    · rintro ⟨hq, hp⟩
      obtain ⟨a, ha⟩ := A.mark.surjective ⟨p, hp⟩
      have eq : A.coord a = p := congrArg Subtype.val ha
      refine ⟨a, ?_, eq⟩
      by_contra hn
      have h : a ∈ range j.incl := by rw [j.image]; exact hn
      obtain ⟨z, rfl⟩ := h
      rw [mark] at eq
      exact (B.mark z).property (show B.coord z ∈ Q by rwa [eq])
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ inj, im]
  exact Set.ncard_sdiff_add_ncard_of_subset sub fin

omit [CompactSpace S] in
/-- Compare the two straightened representatives by strict Schwarz–Pick. -/
theorem strict_filling (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    {Q : Set S} (fin : Q.Finite) (hp : 3 ≤ P.ncard) (sub : P ⊂ Q)
    (x : TeichmullerSpace S Q) {D : Set S} (hQ : EssentialCurve Q D)
    (hP : EssentialCurve P D) :
    geodesicLength (TeichmullerSpace.forget sub.1 x) D < geodesicLength x D := by
  let := HasStraightening.of_sphere sphere
  let := sphere.some.symm.compactSpace
  exact Surface.FiniteType.strict_filling fin (Or.inl ⟨sphere,hp⟩) sub x hQ.2.1 ((Surface.FiniteType.essential_sphere sphere).mpr hP)

/-- The selected family contains one representative of each class at or
above the right endpoint. -/
def Selected {n : ℕ} (x : TeichmullerSpace S P) (b : ℝ) (Γ : Multicurve P n) : Prop :=
  (∀ i, b ≤ logWeight x (Γ.curve i)) ∧
    ∀ C, EssentialCurve P C → b ≤ logWeight x C → ∃ i, CurveIsotopic P C (Γ.curve i)

omit [CompactSpace S] in
/-- Enumerate short classes at the postcritical marking. -/
theorem short_representatives (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    (U : Set ℝ) (short : U ⊆ Ioi cutoff)
    (ne : (spectrumW x ∩ U).Nonempty) :
    ∃ (n : ℕ) (Γ : Multicurve F.P n),
      (∀ i, logWeight x (Γ.curve i) ∈ U) ∧
      ∀ C, EssentialCurve F.P C → logWeight x C ∈ U → ∃ i, CurveIsotopic F.P C (Γ.curve i) :=
  sphere_short_representatives F.sphere F.pcf hp x U short ne

omit [CompactSpace S] in
theorem short_count (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P) :
    (spectrumW x ∩ Ioi cutoff).Finite ∧
      (spectrumW x ∩ Ioi cutoff).ncard ≤ F.P.ncard - 3 :=
  sphere_short_count F.sphere F.pcf hp x

omit [CompactSpace S] in
theorem length_gap (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {J : ℝ} (hj : 0 < J) :
    ∃ b, LowestGap (spectrumW x) cutoff J b ∧
      b ≤ cutoff + (((F.P.ncard - 3 : ℕ) : ℝ) + 1) * J :=
  lowest_gap (short_count F hp x).1 (short_count F hp x).2 hj

/-- Every preimage component, before filling, taken up to isotopy relative
to the *full* inverse image of the marks. -/
def FullComponent (C D : Set S) : Prop :=
  ∃ z ∈ F.f ⁻¹' C, CurveIsotopic (F.f ⁻¹' F.P) (connectedComponentIn (F.f ⁻¹' C) z) D

omit [ConnectedSpace S] [SecondCountableTopology S] [OrientedSurface S] in
/-- Move the target representative by an isotopy and lift this isotopy
relative to the full puncture set. -/
theorem full_component_transport {C D E : Set S} (h : FullComponent F C D)
    (iso : CurveIsotopic F.P C E) : FullComponent F E D := by
  obtain ⟨z, hz, hd⟩ := h
  obtain ⟨u, ⟨H, hH⟩, rfl⟩ := iso
  obtain ⟨v, ⟨K, hK⟩, comm⟩ :=
    F.liftsToPreimage u ⟨H.symm, fun t => hH (unitInterval.symm t)⟩
  have pre : v '' (F.f ⁻¹' C) = F.f ⁻¹' (u '' C) := by
    ext a
    obtain ⟨b, rfl⟩ := v.surjective a
    rw [v.injective.mem_set_image, mem_preimage, mem_preimage, comm, u.injective.mem_set_image]
  have hv : CurveIsotopic (F.f ⁻¹' F.P) (connectedComponentIn (F.f ⁻¹' C) z)
      (connectedComponentIn (F.f ⁻¹' (u '' C)) (v z)) :=
    ⟨v, ⟨K.symm, fun t => hK (unitInterval.symm t)⟩, by rw [v.image_connectedComponentIn hz, pre]⟩
  exact ⟨v z, pre ▸ mem_image_of_mem v hz, hv.symm.trans hd⟩

/-- Transport a single component to a geodesic target representative,
keeping the actual cardinality of its fiber. This holds even if the source
component becomes peripheral after filling. -/
theorem full_component_formula (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {C : Set S} (hc : EssentialCurve F.P C) {z : S} (hz : z ∈ F.f ⁻¹' C)
    {p : S} (hpC : p ∈ C) :
    let D := connectedComponentIn (F.f ⁻¹' C) z
    EssentialCurve (F.f ⁻¹' F.P) D ∧
      geodesicLength (F.fullPullback x) D = ((D ∩ F.f ⁻¹' {p}).ncard : ℝ) *
        geodesicLength x C := by
  let D := connectedComponentIn (F.f ⁻¹' C) z
  obtain ⟨A, B, cov⟩ := full_models F hp x
  obtain ⟨g, hg, iso⟩ := A.straightens C hc
  have base : geodesicLength x C = g.length :=
    (isotopic_length iso x).trans (A.realizes g hg).2
  obtain ⟨u, ⟨H, hH⟩, hu⟩ := iso
  change u '' C = A.curve g at hu
  obtain ⟨v, ⟨K, hK⟩, comm⟩ :=
    F.liftsToPreimage u ⟨H.symm, fun t => hH (unitInterval.symm t)⟩
  have pre (E : Set S) : v '' (F.f ⁻¹' E) = F.f ⁻¹' (u '' E) := by
    ext a
    obtain ⟨b, rfl⟩ := v.surjective a
    rw [v.injective.mem_set_image, mem_preimage, mem_preimage, comm, u.injective.mem_set_image]
  have vz : v z ∈ F.f ⁻¹' A.curve g := by
    rw [← hu, ← pre]
    exact mem_image_of_mem v hz
  have hcg : EssentialCurve F.P (A.curve g) := (A.realizes g hg).1
  have zero : A.coord (g.path 0) ∈ A.curve g := ⟨_, ⟨0, rfl⟩, rfl⟩
  have pos := hcg.component_fiber_pos vz zero
  obtain ⟨w, hw, hw0⟩ :=
    (Set.ncard_pos ((F.fiber_finite _).inter_of_right _)).mp pos
  obtain ⟨h, hh, _, img, path⟩ := cov.lift g hg w hw0
  rw [← connectedComponentIn_eq hw] at img
  have image : v '' D = B.curve h := by
    unfold D
    rw [v.image_connectedComponentIn hz, pre, hu, img]
  have isoD : CurveIsotopic (F.f ⁻¹' F.P) D (B.curve h) :=
    ⟨v, ⟨K.symm, fun t => hK (unitInterval.symm t)⟩, image⟩
  have up : u p ∈ A.curve g := by rw [← hu]; exact mem_image_of_mem u hpC
  have card : (D ∩ F.f ⁻¹' {p}).ncard =
      (B.curve h ∩ F.f ⁻¹' {A.coord (g.path 0)}).ncard := by
    rw [← ncard_image_of_injective _ v.injective, Set.image_inter v.injective, image,
      pre, Set.image_singleton, img]
    exact hcg.component_fiber_eq _ up zero
  have len : h.length =
      ((B.curve h ∩ F.f ⁻¹' {A.coord (g.path 0)}).ncard : ℝ) * g.length := by
    rw [GeodesicModel.curve, ClosedGeodesic.trace, ← Set.range_comp]
    exact period_by_fiber (u := A.coord ∘ g.path) (v := B.coord ∘ h.path)
      F.f g.pos h.pos (fun t => congrArg A.coord (g.periodic t))
      (fun t => congrArg B.coord (h.periodic t))
      (fun _ hs _ ht he => hg hs ht ((Subtype.val_injective.comp A.mark.injective) he))
      (fun _ hs _ ht he => hh hs ht ((Subtype.val_injective.comp B.mark.injective) he)) path
  have good : EssentialCurve (F.f ⁻¹' F.P) (B.curve h) ∧
      geodesicLength (F.fullPullback x) (B.curve h) = h.length := B.realizes h hh
  refine ⟨isoD.symm.essential good.1, ?_⟩
  change geodesicLength (F.fullPullback x) D = ((D ∩ F.f ⁻¹' {p}).ncard : ℝ) *
    geodesicLength x C
  rw [isotopic_length isoD _, good.2, len, card, base]

/-- Classical length formula on a covering and strict decrease on filling
extra punctures. The equality is applied before forgetting. -/
theorem full_lift_geometry (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {C D : Set S} (hc : EssentialCurve F.P C) (comp : FullComponent F C D) :
    EssentialCurve (F.f ⁻¹' F.P) D ∧
    (∃ k : ℕ, 0 < k ∧ k ≤ F.degree ∧
      geodesicLength (F.fullPullback x) D = k * geodesicLength x C) ∧
    (EssentialCurve F.P D → geodesicLength (F.sigma x) D <
      geodesicLength (F.fullPullback x) D) := by
  obtain ⟨z, hz, iso⟩ := comp
  let p := hc.1.some.symm 1
  obtain ⟨he, len⟩ := full_component_formula F hp x hc hz p.property
  have hd := iso.essential he
  refine ⟨hd, ⟨_, hc.component_fiber_pos hz p.property, ?_, ?_⟩, ?_⟩
  · have upper := Set.ncard_le_ncard
      (show connectedComponentIn (F.f ⁻¹' C) z ∩ F.f ⁻¹' {p.val} ⊆ F.f ⁻¹' {p.val} from
        inter_subset_right) (F.fiber_finite p.val)
    rwa [F.card_fiber_off_P (Set.disjoint_left.mp hc.2.1 p.property)] at upper
  · exact (isotopic_length iso _).symm.trans len
  · intro he'
    rw [F.sigma_factorization, Function.comp_apply]
    exact strict_filling F.sphere F.preimage_finite hp (strict_preimage F hp) _ hd he'

/-- The underlying geodesic of a sufficiently short projected geodesic
is simple by 6.7. No gap hypothesis belongs in this geometric input. -/
theorem projects_short (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {D : Set S} (hd : EssentialCurve (F.f ⁻¹' F.P) D)
    (small : geodesicLength (F.fullPullback x) D < 2 * Collar.shortLimit) :
    ∃ C, EssentialCurve F.P C ∧ FullComponent F C D := by
  obtain ⟨A, B, cov⟩ := full_models F hp x
  obtain ⟨h, hs, hi⟩ := B.straightens _ hd
  have eq : geodesicLength (F.fullPullback x) D = h.length :=
    (isotopic_length hi _).trans (B.realizes h hs).2
  obtain ⟨g, path⟩ := cov.project h hs
  -- The upstairs period is a period downstairs, though it need not be primitive.
  have le : g.length ≤ h.length := by
    apply g.primitive _ h.pos
    intro t
    change g.path (t + h.length) = g.path t
    apply (show Function.Injective A.coord from Subtype.val_injective.comp A.mark.injective)
    rw [← path, ← path, show h.path (t + h.length) = h.path t from h.periodic t]
  have simple : g.Simple := g.simple_of_noCrossing fun hx =>
    (not_lt_of_ge (HyperbolicSurface.self_crossing_bound A.X A.cover g hx))
      (le.trans_lt (eq.symm.trans_lt small))
  let z := B.coord (h.path 0)
  obtain ⟨k, _, atZero, img, path'⟩ := cov.lift _ simple z (path 0)
  have hz : z ∈ F.f ⁻¹' A.curve g := ⟨_, ⟨0, rfl⟩, (path 0).symm⟩
  -- The lift through the given point agrees with h by uniqueness of
  -- path lifting. Thus its entire trace is one component of the preimage.
  let lift (a : ClosedGeodesic B.cover) : ℝ → ↥(F.f ⁻¹' F.Pᶜ) :=
    fun t => B.mark (a.path t)
  have cont (a : ClosedGeodesic B.cover) : Continuous (lift a) :=
    B.mark.continuous.comp (B.cover.covering.continuous.comp
      (a.liftLine.continuous.subtype_mk a.liftLine.upper))
  have same : lift k = lift h := by
    apply F.puncturedCover.eq_of_comp_eq (cont k) (cont h) _ 0 (Subtype.ext atZero)
    exact funext fun t => Subtype.ext ((path' t).trans (path t).symm)
  have paths : k.path = h.path :=
    funext fun t => B.mark.injective (congrFun same t)
  refine ⟨A.curve g, (A.realizes _ simple).1, z, hz, ?_⟩
  rw [← img, GeodesicModel.curve, ClosedGeodesic.trace, paths]
  exact hi.symm

omit [CompactSpace S] in
theorem length_pos (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {C : Set S} (hc : EssentialCurve F.P C) : 0 < geodesicLength x C := by
  let := HasStraightening.of_sphere F.sphere
  let := F.sphere.some.symm.compactSpace
  exact (Surface.FiniteType.length_positive F.pcf (Or.inl ⟨F.sphere,hp⟩) ((Surface.FiniteType.essential_sphere F.sphere).mpr hc)
    hc.1.some.symm x).1

/-- The covering formula followed by strict Schwarz–Pick when extra marks
are filled. The strict inequality matters at the endpoint of the gap. -/
theorem essential_lift_weight (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {C D : Set S} (hc : EssentialCurve F.P C) (hd : EssentialLift F C D) :
    logWeight x C - Real.log F.degree < logWeight (F.sigma x) D := by
  obtain ⟨⟨z, hz, h⟩, he⟩ := hd
  have comp : FullComponent F C D := ⟨z, hz, by rw [h]; exact CurveIsotopic.refl _ _⟩
  obtain ⟨_, ⟨k, _, hk, eq⟩, strict⟩ := full_lift_geometry F hp x hc comp
  have pos := length_pos F hp x hc
  have pd : 0 < (F.degree : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) F.degree_ge_two)
  have le : (k : ℝ) ≤ F.degree := by exact_mod_cast hk
  have lt := Real.log_lt_log (length_pos F hp (F.sigma x) he)
    ((strict he).trans_le (eq.le.trans (mul_le_mul_of_nonneg_right le pos.le)))
  rw [Real.log_mul pd.ne' pos.ne'] at lt
  unfold logWeight
  linarith

/-- Proposition 8.1(a), stability of any exact choice of representatives. -/
theorem stable_of_gap (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {J b : ℝ} (g : LowestGap (spectrumW x) cutoff J b)
    (hj : Real.log F.degree + 2 * dist x (F.sigma x) ≤ J)
    {n : ℕ} (Γ : Multicurve F.P n) (sel : Selected x b Γ) : Γ.IsStable (F := F) := by
  intro i D hD
  apply sel.2 D hD.2
  rcases g.2.2.1 _ ⟨D, hD.2, rfl⟩ with left|right
  · have lip := (abs_sub_le_iff.mp
      (proposition_7_2_simple (P := F.P) F.sphere F.pcf hp hD.2 x (F.sigma x))).2
    rw [teichMetric_dist F x (F.sigma x)] at hj
    linarith! [sel.1 i, essential_lift_weight F hp x (Γ.essential i) hD]
  · exact right

theorem proposition_8_1_a (hp : 3 ≤ F.P.ncard) (x : TeichmullerSpace S F.P)
    {J b : ℝ} (g : LowestGap (spectrumW x) cutoff J b)
    (hj : Real.log F.degree + 2 * dist x (F.sigma x) ≤ J)
    (ne : (spectrumW x ∩ Ici b).Nonempty) :
    ∃ (n : ℕ) (Γ : StableMulticurve F n), Selected x b Γ.toMulticurve := by
  have h : Ici b ⊆ Ioi cutoff := by
    intro r hr
    have : b ≤ r := hr
    change cutoff < r
    linarith [g.1, g.2.1]
  obtain ⟨n, Γ, sel⟩ := short_representatives F hp x _ h ne
  exact ⟨n, Γ.bundle (stable_of_gap F hp x g hj Γ sel), sel⟩

end DouadyHubbard
