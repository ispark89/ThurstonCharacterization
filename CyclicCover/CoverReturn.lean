/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.OrbitArcs
public import Foundations.SurfaceTopology.Epstein.EpsteinEssential
public import Foundations.SurfaceTopology.Epstein.EpsteinMarked
public import Foundations.SurfaceTopology.Epstein.EpsteinParallelDeck
public import Foundations.RiemannSurfaces.GenusZero
public import Foundations.RiemannSurfaces.Flat.CoverReturn
public import Foundations.RiemannSurfaces.Flat.ReturnBoundary
public import Foundations.RiemannSurfaces.Flat.FlatPartition

@[expose] public section
/-! # Vertical returns in the cyclic deck quotient

Use the actual orbit projection supplied by `orbit_covering`. Integer
equivariance shows that the entire preimage of the projected core is
one line. No independent uniqueness-of-lifted-core hypothesis is needed.
-/
open Surface Surface.Curves Surface.Covering Surface.FiniteType Set Topology Function Filter
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat

/-- Saturating an equivariant lifted line by the cyclic deck action
does not enlarge its trace. -/
theorem deckOrbit_preimage_line (d : ℂ ≃ₜ ℂ) {u : ℝ → ℂ}
    (step : ∀ t, d (u t) = u (t+1)) :
    deckOrbitMap d ⁻¹' (deckOrbitMap d '' range u) = range u := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro z ⟨_,⟨t,rfl⟩,eq⟩
  obtain ⟨n,hn⟩ := (show ∃ i : ℤ, (d^i) (u t) = z from Quotient.exact eq)
  exact ⟨t+n,(deck_zpow_step d step n t).symm.trans hn⟩

variable {X S : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}
  [TopologicalSpace S]

/-- Project the covering plane to the cyclic quotient realized as a
punctured marked surface, then identify the full inverse image
of the projected core. -/
theorem cyclic_plane_core {p : ℂ → S} (cov : IsCoveringMap p)
    (d : ℂ ≃ₜ ℂ) (deck : ∀ z, p (d z) = p z)
    {u : ℝ → ℂ} (iu : Injective u) (step : ∀ t, d (u t) = u (t+1))
    (h : Quotient (deckOrbitRel d) ≃ₜ ↥(Pᶜ : Set X)) (A : Cylinder P)
    (core : A.core = (Subtype.val ∘ h ∘ deckOrbitMap d) '' range u) :
    IsCoveringMap (h ∘ deckOrbitMap d) ∧
    A.core ⊆ range (Subtype.val ∘ h ∘ deckOrbitMap d) ∧
    (Subtype.val ∘ h ∘ deckOrbitMap d) ⁻¹' A.core = range u := by
  refine ⟨(orbit_covering cov d deck iu step).homeomorph_comp h,?_,?_⟩
  · rw [core]
    exact image_subset_range _ _
  · rw [core]
    ext z
    constructor
    · rintro ⟨y,hy,ey⟩
      exact (deckOrbit_preimage_line d step).subset
        ⟨y,hy,h.injective (Subtype.ext ey)⟩
    · exact fun hz => ⟨z,hz,rfl⟩

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] {q : QuadraticDifferential P}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Passing to the actual cyclic covering eliminates distinct lifted
core lines. Testing no-return only on the universal covering plane is
both necessary and sufficient. -/
theorem noVerticalReturn_iff_cyclic_plane {p : ℂ → S} (cov : IsCoveringMap p)
    (d : ℂ ≃ₜ ℂ) (deck : ∀ z, p (d z) = p z)
    {u : ℝ → ℂ} (iu : Injective u) (step : ∀ t, d (u t) = u (t+1))
    (h : Quotient (deckOrbitRel d) ≃ₜ ↥(Pᶜ : Set X)) (A : Cylinder P)
    (core : A.core = (Subtype.val ∘ h ∘ deckOrbitMap d) '' range u) :
    NoVerticalReturn q A ↔
      NoPlanarVerticalReturn q (Subtype.val ∘ h ∘ deckOrbitMap d) (range u) := by
  obtain ⟨cp,above,line⟩ := cyclic_plane_core cov d deck iu step h A core
  exact noVerticalReturn_iff_planar A cp above line

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Construct the planar vertical return data from an actual failure
of no-return. The planar curve carrying the endpoints is a closed
embedded line, and the lift is defined on an open convex neighborhood
of the full returning segment. -/
theorem cyclic_planar_return_of_failure [T2Space S]
    {p : ℂ → S} (cov : IsCoveringMap p)
    (d : ℂ ≃ₜ ℂ) (deck : ∀ z, p (d z) = p z)
    {u : ℝ → ℂ} (cu : Continuous u) (iu : Injective u)
    (simple : Simple (p ∘ u)) (step : ∀ t, d (u t) = u (t+1))
    (h : Quotient (deckOrbitRel d) ≃ₜ ↥(Pᶜ : Set X)) (A : Cylinder P)
    (core : A.core = (Subtype.val ∘ h ∘ deckOrbitMap d) '' range u)
    (ret : ¬ NoVerticalReturn q A) :
    let π := Subtype.val ∘ h ∘ deckOrbitMap d
    IsClosedEmbedding u ∧ π ⁻¹' A.core = range u ∧
    (∀ y : ℂ, ContinuousAt π y ∧ ∃ U ∈ 𝓝 y, InjOn π U) ∧
    ∃ (W : Set ℂ) (F : ℂ → ℂ) (x a b : ℝ),
      IsOpen W ∧ Convex ℝ W ∧ ContinuousOn F W ∧
      NaturalDevelopment q W (π ∘ F) ∧ a < b ∧
      (∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ W) ∧
      F ((x:ℂ)+(a:ℂ)*Complex.I) ∈ range u ∧
      F ((x:ℂ)+(b:ℂ)*Complex.I) ∈ range u := by
  obtain ⟨cp,_,line⟩ := cyclic_plane_core cov d deck iu step h A core
  have emb := simple.lift_closed_embedding cov cu (fun _ => rfl) iu
  refine ⟨emb,line,planeProjection_local cp,?_⟩
  rw [noVerticalReturn_iff_cyclic_plane cov d deck iu step h A core] at ret
  unfold NoPlanarVerticalReturn at ret
  push Not at ret
  obtain ⟨W,F,wo,wc,cf,nd,x,a,b,ab,seg,ha,hb⟩ := ret
  exact ⟨W,F,x,a,b,wo,wc,cf,nd,ab,seg,ha,hb⟩

/-- A vertical segment is tested on the cyclic quotient by projection to
the original differential. No atlas or finite-area condition on the
infinite cover is part of this definition. -/
def NoCyclicVerticalReturn (q : QuadraticDifferential P) (d : ℂ ≃ₜ ℂ)
    (k : Quotient (deckOrbitRel d) → X) (L : Set (Quotient (deckOrbitRel d))) : Prop :=
  ∀ (D : Set ℂ) (f : ℂ → Quotient (deckOrbitRel d)), IsOpen D → ContinuousOn f D →
    NaturalDevelopment q D (k ∘ f) → ∀ (x a b : ℝ), a < b →
      (∀ t ∈ Icc a b, (x:ℂ)+(t:ℂ)*Complex.I ∈ D) →
      f ((x:ℂ)+(a:ℂ)*Complex.I) ∈ L → f ((x:ℂ)+(b:ℂ)*Complex.I) ∉ L

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- For an arbitrary original surface, no-return on the cyclic quotient
is equivalent to no-return to one and the same lifted proper line on
the covering plane. The differential stays on the original surface. -/
theorem noCyclicVerticalReturn_iff_planar {p : ℂ → S} (cov : IsCoveringMap p)
    (d : ℂ ≃ₜ ℂ) (deck : ∀ z, p (d z) = p z)
    {u : ℝ → ℂ} (iu : Injective u) (step : ∀ t, d (u t) = u (t+1))
    {k : Quotient (deckOrbitRel d) → X} {π : ℂ → X}
    (factor : ∀ z, k (deckOrbitMap d z) = π z) :
    NoCyclicVerticalReturn q d k (deckOrbitMap d '' range u) ↔
      NoPlanarVerticalReturn q π (range u) := by
  classical
  have cp := orbit_covering cov d deck iu step
  have line (z : ℂ) : deckOrbitMap d z ∈ deckOrbitMap d '' range u ↔ z ∈ range u :=
    Set.ext_iff.mp (deckOrbit_preimage_line d step) z
  constructor
  · intro nr W F wo _ cf nf x a b ab seg ha hb
    have nd : NaturalDevelopment q W (k ∘ deckOrbitMap d ∘ F) :=
      nf.congr_open wo (fun z _ => factor (F z))
    exact nr W _ wo (cp.continuous.comp_continuousOn cf) nd x a b ab seg
      ((line _).mpr ha) ((line _).mpr hb)
  · intro nr D f od cf nd x a b ab seg ha hb
    let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*Complex.I
    obtain ⟨W,wo,wc,wd,sw⟩ := vertical_convex_neighborhood od seg
    let z₀ : W := ⟨z a,sw a ⟨le_rfl,ab.le⟩⟩
    let : ContractibleSpace W := wc.contractibleSpace ⟨_,z₀.property⟩
    let := wo.locallyPathConnectedSpace
    let g : C(W, Quotient (deckOrbitRel d)) := ⟨_,(cf.mono wd).domRestrict⟩
    obtain ⟨c,hc,st⟩ := ha
    obtain ⟨G,⟨_,pr⟩,_⟩ := cp.existsUnique_continuousMap_lifts g z₀ c st
    let F : ℂ → ℂ := fun z => if hz : z ∈ W then G ⟨z,hz⟩ else 0
    have e (w : ℂ) (hw : w ∈ W) : F w = G ⟨w,hw⟩ := dite_eq_left hw
    have cF : ContinuousOn F W := continuousOn_iff_continuous_domRestrict.mpr
      (G.continuous.congr (fun y => (e y y.property).symm))
    have lift (w : ℂ) (hw : w ∈ W) : deckOrbitMap d (F w) = f w := by
      rw [e w hw]
      exact congrFun pr ⟨w,hw⟩
    have eq : EqOn (π ∘ F) (k ∘ f) W := by
      intro w hw
      exact (factor (F w)).symm.trans (congrArg k (lift w hw))
    have f₀ : F (z a) ∈ range u := (line _).mp (by
      rw [lift _ (sw a ⟨le_rfl,ab.le⟩)]
      exact ⟨c,hc,st⟩)
    have f₁ : F (z b) ∈ range u := (line _).mp (by
      rw [lift _ (sw b ⟨ab.le,le_rfl⟩)]
      exact hb)
    exact nr W F wo wc cF ((nd.mono wd).congr_open wo eq) x a b ab sw f₀ f₁

/-- The full preimage of the downstairs core need not be one line.
Near a point of the selected lift it agrees with that lift. -/
theorem lifted_core_local [T2Space S] {p : ℂ → S} (cov : IsCoveringMap p)
    {g : ℝ → S} (sg : Simple g) {u : ℝ → ℂ} (cu : Continuous u)
    (pr : ∀ t, p (u t) = g t) {y : ℂ} (hy : y ∈ range u) :
    ∀ᶠ z in 𝓝 y, p z ∈ range g → z ∈ range u := by
  obtain ⟨t,rfl⟩ := hy
  obtain ⟨O,op,yo,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective (u t)
  obtain ⟨V,vo,eq⟩ := isOpen_induced_iff.mp (sg.cover.isOpenMap _ (op.preimage cu))
  have mem : p (u t) ∈ V := by
    rw [pr]
    change Set.rangeFactorization g t ∈ Subtype.val ⁻¹' V
    rw [eq]
    exact mem_image_of_mem _ yo
  filter_upwards [op.mem_nhds yo,cov.continuous.continuousAt (vo.mem_nhds mem)] with z hz hv
  rintro ⟨r,hr⟩
  have rv : Set.rangeFactorization g r ∈ Subtype.val ⁻¹' V := by
    change g r ∈ V
    rwa [hr]
  rw [eq] at rv
  obtain ⟨s,hs,se⟩ := rv
  exact ⟨s,inj hs hz ((pr s).trans ((congrArg Subtype.val se).trans hr))⟩

/-- The map from the deck quotient back to the base component is a
covering. Over a small embedded ball, use the distinct projections of
all its lifts as sheets. Two projected lifts meeting at even one point
agree everywhere on the ball, by uniqueness of lifting upstairs. -/
theorem deckOrbit_factor_covering {p : ℂ → S} (cov : IsCoveringMap p)
    (onto : Surjective p) {d : ℂ ≃ₜ ℂ} (deck : ∀ z, p (d z) = p z)
    {r : Quotient (deckOrbitRel d) → S} (loc : IsLocalHomeomorph r)
    (factor : ∀ z, r (deckOrbitMap d z) = p z) : IsCoveringMap r := by
  classical
  intro x
  obtain ⟨z,hz⟩ := onto x
  obtain ⟨U,op,zu,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective z
  obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp op z zu
  let B := Metric.ball z ε
  have bo : IsOpen B := Metric.isOpen_ball
  let z₀ : B := ⟨z,Metric.mem_ball_self ep⟩
  let : ContractibleSpace B := (convex_ball z ε).contractibleSpace ⟨_,z₀.property⟩
  let := bo.locallyPathConnectedSpace
  let φ : C(B,S) := ⟨p ∘ Subtype.val,cov.continuous.comp continuous_subtypeVal⟩
  have emb : IsOpenEmbedding φ :=
    (cov.isLocalHomeomorph.comp bo.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      (fun a b e => Subtype.ext (inj (sub a.property) (sub b.property) e))
  let ι := {W : Set (Quotient (deckOrbitRel d)) //
    ∃ f : C(B,ℂ), p ∘ f = φ ∧ W = range (deckOrbitMap d ∘ f)}
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let : Nonempty ι := ⟨⟨_,⟨⟨Subtype.val,continuous_subtypeVal⟩,rfl,rfl⟩⟩⟩
  let : Nonempty (S → Quotient (deckOrbitRel d)) := ⟨fun _ => deckOrbitMap d z⟩
  let V (i : ι) := i.val
  have repr (i : ι) : ∃ f : C(B,ℂ), p ∘ f = φ ∧ V i = range (deckOrbitMap d ∘ f) := i.property
  have base (f : C(B,ℂ)) (h : p ∘ f = φ) (t : B) :
      r ((deckOrbitMap d ∘ f) t) = φ t := (factor (f t)).trans (congrFun h t)
  have onto' (i : ι) : SurjOn r (V i) (range φ) := by
    obtain ⟨f,h,e⟩ := repr i
    rw [e]
    rintro _ ⟨t,rfl⟩
    exact ⟨_,mem_range_self t,base f h t⟩
  have inj' (i : ι) : InjOn r (V i) := by
    obtain ⟨f,h,e⟩ := repr i
    rw [e]
    rintro _ ⟨t,rfl⟩ _ ⟨s,rfl⟩ eq
    rw [base f h,base f h] at eq
    rw [emb.injective eq]
  have op' (i : ι) {W : Set S} (subW : W ⊆ range φ) :
      IsOpen W ↔ IsOpen (r ⁻¹' W ∩ V i) := by
    constructor
    · intro hW
      apply (hW.preimage loc.continuous).inter
      obtain ⟨f,h,e⟩ := repr i
      rw [e,range_comp]
      exact deckOrbitMap_open _ _ (cov.isLocalHomeomorph.isOpenEmbedding_of_comp
        (h.symm ▸ emb) f.continuous).isOpen_range
    · intro hW
      have eq : r '' (r ⁻¹' W ∩ V i) = W := by
        refine Subset.antisymm (image_subset_iff.mpr inter_subset_left) ?_
        intro y hy
        obtain ⟨t,ht,rfl⟩ := onto' i (subW hy)
        exact ⟨t,⟨hy,ht⟩,rfl⟩
      exact eq ▸ loc.isOpenMap _ hW
  have dj : Pairwise (Function.onFun Disjoint V) := by
    intro i j ne
    obtain ⟨f,hf,ef⟩ := repr i
    obtain ⟨g,hg,eg⟩ := repr j
    change Disjoint (V i) (V j)
    rw [ef,eg]
    apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ ⟨s,h⟩
    have st : s = t := emb.injective ((base g hg s).symm.trans ((congrArg r h).trans (base f hf t)))
    subst s
    obtain ⟨n,hn⟩ := (show ∃ n : ℤ, (d^n) (g t) = f t from Quotient.exact h)
    have agree : p ∘ ((d^n) ∘ g) = p ∘ f := by
      funext w
      exact (deck_zpow_over d deck n (g w)).trans (congrFun (hg.trans hf.symm) w)
    have eq := cov.eq_of_comp_eq ((d^n).continuous.comp g.continuous) f.continuous agree t hn
    apply ne
    apply Subtype.ext
    change V i = V j
    rw [ef,eg,← eq]
    congr 1
    funext w
    exact (Quotient.sound (s:=deckOrbitRel d) ⟨n,rfl⟩).symm
  have full : r ⁻¹' range φ ⊆ ⋃ i, V i := by
    intro y hy
    obtain ⟨w,rfl⟩ := Quotient.exists_rep y
    obtain ⟨t,ht⟩ := hy
    obtain ⟨f,⟨ft,hf⟩,_⟩ := cov.existsUnique_continuousMap_lifts φ t w
      ((factor w).symm.trans ht.symm)
    exact mem_iUnion.mpr ⟨⟨_,f,hf,rfl⟩,t,congrArg (deckOrbitMap d) ft⟩
  exact (IsEvenlyCovered.of_trivialization
    (t := emb.isOpen_range.trivializationDiscrete V (range φ) op' inj' onto' dj full)
    (show x ∈ range φ from ⟨z₀,hz⟩)).to_isEvenlyCovered_preimage

open Surface.Epstein Thurston

/-- Construct the actual plane, deck action, orbit quotient and
projected core from a topologically essential cylinder. The base
component is chosen inside the complement of the closed marks.
The orientation comes from the analytic atlas. -/
theorem essential_core_cyclic_cover [SecondCountableTopology X]
    (closed : IsClosed P) (A : Cylinder P) (ess : Surface.FiniteType.Essential P A.core) :
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ U ⊆ Pᶜ ∧
    ∃ (p : ℂ → U) (d : ℂ ≃ₜ ℂ) (u : ℝ → ℂ) (r : Quotient (deckOrbitRel d) → U),
      IsCoveringMap p ∧ Surjective p ∧ IsClosedEmbedding u ∧ Simple (p ∘ u) ∧
      (∀ z, p (d z) = p z) ∧ (∀ t, d (u t) = u (t+1)) ∧
      IsCoveringMap (deckOrbitMap d) ∧ IsCoveringMap r ∧
      (∀ z, r (deckOrbitMap d z) = p z) ∧
      A.core = (Subtype.val ∘ p) '' range u ∧
      (∀ y ∈ range u, ∀ᶠ z in 𝓝 y, (p z).val ∈ A.core → z ∈ range u) ∧
      (∀ Q : QuadraticDifferential P,
        NoCyclicVerticalReturn Q d (Subtype.val ∘ r) (deckOrbitMap d '' range u) ↔
          NoPlanarVerticalReturn Q (Subtype.val ∘ p) (range u)) := by
  let : ChartedSpace Plane X := SphereUniformization.realCharts
  let : OrientedSurface X := SphereUniformization.orientation
  let e := ess.1.some.symm
  let g := walk e
  have sg : Simple g := walk_simple e
  have rg : range g = A.core := walk_range e
  have av (t : ℝ) : g t ∉ P :=
    disjoint_left.mp ess.2.1 (rg ▸ mem_range_self (f := g) t)
  have free : Free P g g := of_iso sg sg av (CurveIsotopic.refl _ _)
  obtain ⟨U,op,conn,sub,v,_,sv,_,_,vg,_⟩ := free_restriction closed sg sg free
  let := restricted_charts op
  let := restricted_oriented op
  let := isConnected_iff_connectedSpace.mp conn
  have rv : Subtype.val '' range v = A.core := by rw [← range_comp,vg,rg]
  have n : ¬ BoundsDisk (range v) := by
    intro disk
    have rel := disk.rel sub
    rw [rv] at rel
    exact essential_no_disk closed ess (CurveIsotopic.refl _ _) rel
  obtain ⟨p,cov,onto⟩ := planar_cover_of_essential sv (oriented_bicollar sv) n
  obtain ⟨z,hz⟩ := onto (v 0)
  obtain ⟨u,⟨_,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨v,sv.cont⟩ : C(ℝ,U)) 0 z hz
  have pu (t : ℝ) : p (u t) = v t := congrFun pr t
  have iu := essential_lifts cov sv n u u.continuous pu
  have hu := sv.lift_closed_embedding cov u.continuous pu iu
  obtain ⟨d,dk,step⟩ := periodic_lift_deck cov sv.period u.continuous pu
  obtain ⟨r,_,_,factor,loc⟩ := deckOrbit_factor cov d dk
  have se : Simple (p ∘ u) := by rw [show p ∘ u = v from funext pu]; exact sv
  refine ⟨U,op,conn,sub,p,d,u,r,cov,onto,hu,se,dk,step,
    orbit_covering cov d dk iu step,deckOrbit_factor_covering cov onto dk loc factor,factor,?_,?_,?_⟩
  · rw [image_comp,← range_comp,show p ∘ u = v from funext pu,rv]
  · intro y hy
    filter_upwards [lifted_core_local cov sv u.continuous pu hy] with w hw
    intro h
    apply hw
    rw [← rv] at h
    exact Subtype.val_injective.mem_set_image.mp h
  · intro Q
    exact noCyclicVerticalReturn_iff_planar cov d dk iu step (fun w => congrArg Subtype.val (factor w))

/-- A return in the cyclic cover forces a compact embedded disk in the
covering plane. Its two sides are a regular vertical segment in a
lifted development and a subarc of the selected horizontal line.
The projection is allowed to have many different lifts of the core. -/
theorem cyclic_return_disk_of_failure (A : Cylinder P) (hA : q.horizontal A)
    {U : Set X} {p : ℂ → U} (cov : IsCoveringMap p)
    {d : ℂ ≃ₜ ℂ} (deck : ∀ z, p (d z) = p z)
    {u : ℝ → ℂ} (hu : IsClosedEmbedding u) (step : ∀ t, d (u t) = u (t+1))
    {r : Quotient (deckOrbitRel d) → U} (factor : ∀ z, r (deckOrbitMap d z) = p z)
    (core : A.core = (Subtype.val ∘ p) '' range u)
    (loc : ∀ y ∈ range u, ∀ᶠ z in 𝓝 y, (p z).val ∈ A.core → z ∈ range u)
    (ret : ¬ NoCyclicVerticalReturn q d (Subtype.val ∘ r) (deckOrbitMap d '' range u)) :
    ∃ (W : Set ℂ) (F : ℂ → ℂ) (x a b : ℝ),
      IsOpen W ∧ Convex ℝ W ∧ ContinuousOn F W ∧
      NaturalDevelopment q W (Subtype.val ∘ p ∘ F) ∧ a < b ∧
      (∀ t ∈ Icc a b, verticalPoint x t ∈ W) ∧
      F (verticalPoint x a) ∈ range u ∧ F (verticalPoint x b) ∈ range u ∧
      (∀ t ∈ Ioo a b, F (verticalPoint x t) ∉ range u) ∧
      InjOn (F ∘ verticalPoint x) (Icc a b) ∧
      ∃ B : Set ℂ, Nonempty (Surface.Disk.UnitDisk ≃ₜ B) ∧
        (F ∘ verticalPoint x) '' Icc a b ⊆ frontier B ∧
        frontier B ⊆ (F ∘ verticalPoint x) '' Icc a b ∪ range u ∧
        Disjoint (interior B) ((F ∘ verticalPoint x) '' Icc a b ∪ range u) ∧
        Mesh.Aligned q (Subtype.val ∘ p) (frontier B) ∧
        (∀ y ∈ frontier B, (p y).val ∉ singularSet q) := by
  have eq : NoCyclicVerticalReturn q d (Subtype.val ∘ r) (deckOrbitMap d '' range u) ↔
      NoPlanarVerticalReturn q (Subtype.val ∘ p) (range u) :=
    noCyclicVerticalReturn_iff_planar cov d deck hu.injective step
      (fun w => congrArg Subtype.val (factor w))
  rw [eq] at ret
  unfold NoPlanarVerticalReturn at ret
  push Not at ret
  obtain ⟨W,F,wo,wc,cf,nf,x,a,b,ab,seg,ha,hb⟩ := ret
  have axis : range u ⊆ (Subtype.val ∘ p) ⁻¹' A.core := by
    rw [core]
    exact subset_preimage_image _ _
  obtain ⟨T,hT,hend,miss,inj,disk⟩ := nf.lifted_return_disk wo cf (planeProjection_local cov)
    A hA hu axis loc (x := x) ab seg ha hb
  have sub : ∀ t ∈ Icc a T, verticalPoint x t ∈ W := fun t ht => seg t ⟨ht.1,ht.2.trans hT.2⟩
  obtain ⟨B,homeo,b1,b2,b3⟩ := disk
  exact ⟨W,F,x,a,T,wo,wc,cf,nf,hT.1,sub,ha,hend,miss,inj,B,homeo,b1,b2,b3,
    nf.return_boundary_aligned wo cf A hA hu.isClosed_range axis sub inj b2,
    nf.return_boundary_regular A hA axis sub b2⟩

end RiemannSurface.Flat
