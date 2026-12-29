/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Foundations.TeichmullerSpaces.Sheets
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteStrebel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
open HyperbolicSurface.Representatives
/-!
# Douady–Hubbard §4 (pp. 274–275). Necessity of the criterion

We use the two cited Strebel theorems and the classification of covers
of an annulus. The absolute value of a peripheral eigenvector supplies a
subeigenvector on its positive support. Comparing the total area of its
Strebel cylinders with that of their selected lifts gives the non-strict
bound. Equality forces a local proportionality of quadratic differentials,
which extends globally and contradicts the pole count in §3.
-/
open Surface Thurston Thurston.Sphere Set MeasureTheory Filter Topology
open scoped Thurston.Sphere OnePoint Manifold

namespace Surface
noncomputable section
open SphereQuadratic

namespace SphereQuadratic

variable {P : Set Y}

/-- Pullback of q to the strip is dz². It suffices to check on the
finite coordinate patch, since infinity is an isolated omitted test. -/
def Cylinder.horizontal (A : Cylinder P) (q : Q P) : Prop :=
  ∀ z ∈ strip A.h, A.g z ≠ ∞ →
    coeff q (south (A.g z)) * deriv (south ∘ A.g) z ^ 2 = 1

def Cylinder.maximalFor (A : Cylinder P) (q : Q P) : Prop :=
  A.horizontal q ∧ ∀ B : Cylinder P, B.horizontal q →
    A.region ⊆ B.region → B.region ⊆ A.region

/-- A straight subcylinder, allowing the source strip its own scale,
choice of origin and simultaneous reversal of both coordinates. -/
def Cylinder.straightIn (B A : Cylinder P) : Prop :=
  ∃ (s : ℝ) (t : ℂ), 0 < |s| ∧ |s| * B.c = A.c ∧
    ∀ z ∈ strip B.h, (s : ℂ) * z + t ∈ strip A.h ∧
      B.g z = A.g ((s : ℂ) * z + t)

def Cylinder.qArea (B : Cylinder P) (q : Q P) : ℝ :=
  ∫ z : ℂ in {z : ℂ | (z : Y) ∈ B.region}, ‖coeff q z‖

/-- The regular closed horizontal cylinders cover the sphere up to a
null set. In particular the critical graph is permitted. -/
def ClosedHorizontal (q : Q P) : Prop :=
  ∀ᵐ z : ℂ, ∃ A : Cylinder P, A.maximalFor q ∧ (z : Y) ∈ A.region

/-- Specify the whole horizontal cylinder decomposition, with moduli on
the prescribed positive ray. The uniqueness in 4.2 is that of q, not of
the chosen parametrizations of the cylinders. -/
def StrebelData {n : ℕ} (Γ : Multicurve P n) (v : Fin n → ℝ) (q : Q P) : Prop :=
  area q = 1 ∧ ClosedHorizontal q ∧
    ∃ (A : Fin n → Cylinder P) (s : ℝ), 0 < s ∧
      (∀ i, (A i).maximalFor q ∧ CurveIsotopic P (A i).core (Γ.curve i) ∧
        (A i).modulus = s * v i) ∧
      (∀ i j, i ≠ j → Disjoint (A i).region (A j).region) ∧
      ∀ᵐ z : ℂ, ∃ i, (z : Y) ∈ (A i).region

end SphereQuadratic

namespace SphereQuadratic
variable {P : Set Y}

def curveSystem {n : ℕ} (Γ : Multicurve P n) : Surface.FiniteType.CurveSystem P n where
  nonempty := Γ.nonempty
  curve := Γ.curve
  essential i := (Surface.FiniteType.essential_sphere ⟨Homeomorph.refl _⟩).mpr (Γ.essential i)
  disjoint := Γ.disjoint
  distinct := Γ.distinct

/-- In the polynomial presentation the affine integral computes total area. -/
theorem area_polynomial (q : Q P) : Surface.FiniteType.Presentation.polynomial.area q univ = area q := by
  change (∫ z : ℂ in univ, ‖coeff q z‖) = _
  exact setIntegral_univ

theorem Cylinder.maximal_iff (q : Q P) (A : Cylinder P) :
    Surface.FiniteType.Presentation.polynomial.Maximal q A.toFT ↔ A.maximalFor q := by
  constructor
  · exact fun h => ⟨h.1,fun B => h.2 B.toFT⟩
  · exact fun h => ⟨h.1,fun B => h.2 (ofFT B)⟩

theorem closed_polynomial (q : Q P) :
    Surface.FiniteType.Presentation.polynomial.ClosedLeaves q ↔ ClosedHorizontal q := by
  constructor
  · intro h
    change ∀ᵐ z : ℂ, ∃ A : Surface.FiniteType.Cylinder P, Surface.FiniteType.Presentation.polynomial.Maximal q A ∧
      (z : Y) ∈ A.region at h
    filter_upwards [h] with z hz
    obtain ⟨A,ha,hz⟩ := hz
    exact ⟨_, (Cylinder.maximal_iff q (Cylinder.ofFT A)).mp ha, hz⟩
  · intro h
    change ∀ᵐ z : ℂ, ∃ A : Surface.FiniteType.Cylinder P, Surface.FiniteType.Presentation.polynomial.Maximal q A ∧
      (z : Y) ∈ A.region
    filter_upwards [h] with z hz
    obtain ⟨A,ha,hz⟩ := hz
    exact ⟨A.toFT, (A.maximal_iff q).mpr ha, hz⟩

/-- Transfer the complete decomposition, including the previously
redundant closed-leaf assertion, by the two cylinder conversions. -/
theorem strebel_polynomial {n : ℕ} (Γ : Multicurve P n) (v : Fin n → ℝ) (q : Q P) :
    Surface.FiniteType.Presentation.polynomial.Strebel (curveSystem Γ) v q ↔ StrebelData Γ v q := by
  constructor
  · intro h
    have closed := (closed_polynomial q).mp (Surface.FiniteType.Presentation.closed_of_strebel _ h)
    obtain ⟨unit,A,s,hs,info,sep,full⟩ := h
    exact ⟨(area_polynomial q).symm.trans unit,closed,fun i => Cylinder.ofFT (A i),s,hs,
      fun i => ⟨(Cylinder.maximal_iff q _).mp (info i).1,(info i).2⟩,sep,full⟩
  · rintro ⟨unit,_,A,s,hs,info,sep,full⟩
    exact ⟨(area_polynomial q).trans unit,fun i => (A i).toFT,s,hs,
      fun i => ⟨(Cylinder.maximal_iff q _).mpr (info i).1,(info i).2⟩,sep,full⟩

/-- A maximal horizontal cylinder on a marked sphere automatically
excludes the low-complexity cases. -/
theorem Cylinder.negative {q : Q P} {A : Cylinder P} (ha : A.horizontal q) : Surface.FiniteType.Negative Y P := by
  refine Or.inl ⟨⟨Homeomorph.refl _⟩,?_⟩
  by_contra! low
  have deg := Polynomial.mem_degreeLT.mp q.property
  have zero : q.val = 0 := by
    by_contra ne
    rw [Polynomial.degree_eq_natDegree ne,Nat.cast_lt] at deg
    omega
  have off (z : ℂ) (hz : z ∈ strip A.h) : A.g z = ∞ := by
    by_contra ne
    have := ha _ hz ne
    simp [coeff, zero] at this
  have z : (0 : ℂ) ∈ strip A.h := by simpa [strip] using half_pos A.hpos
  have w : ((A.h / 4 : ℝ) : ℂ) * Complex.I ∈ strip A.h := by
    simp only [strip, Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, zero_mul, add_zero, abs_of_pos (by linarith [A.hpos] : 0 < A.h/4)]
    linarith [A.hpos]
  obtain ⟨k,hk⟩ := (A.embedded _ w _ z).mp ((off _ w).trans (off _ z).symm)
  have e := congrArg Complex.im hk
  simp at e
  linarith [A.hpos]

end SphereQuadratic

/-- Proposition 4.2. -/
theorem proposition_4_2 {P : Set Y} (hp : P.Finite)
    {n : ℕ} (Γ : Multicurve P n) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃! q : Q P, StrebelData Γ v q := by
  have card := (Γ.essential ⟨0,Γ.nonempty⟩).four_le (Homeomorph.refl _) hp
  have neg : Surface.FiniteType.Negative Y P := Or.inl ⟨⟨Homeomorph.refl _⟩,by omega⟩
  exact (existsUnique_congr (strebel_polynomial Γ v)).mp
    (External.finite_jenkins_strebel .polynomial hp neg (curveSystem Γ) v hv)

/-- Proposition 4.3. -/
theorem proposition_4_3 {P : Set Y} (hp : P.Finite)
    (q : Q P) (hclosed : ClosedHorizontal q)
    (A B : Cylinder P) (hA : A.maximalFor q)
    (hcore : CurveIsotopic P B.core A.core) :
    B.modulus * A.c ^ 2 ≤ B.qArea q ∧
      (B.qArea q = B.modulus * A.c ^ 2 → B.straightIn A) :=
  External.finite_strebel_area .polynomial hp (Cylinder.negative hA.1)
    q ((closed_polynomial q).mpr hclosed) A.toFT B.toFT ((A.maximal_iff q).mpr hA) hcore


namespace Strebel
open Matrix
open scoped Matrix.Norms.Operator NNReal ENNReal

variable {P : Set Y} {B : ThurstonMap Y} {n m : ℕ}

/-- Measure the image of a cylinder in the finite affine chart. -/
def footprint (A : Cylinder P) : Set ℂ := {z : ℂ | (z : Y) ∈ A.region}

theorem measurable_footprint (A : Cylinder P) : MeasurableSet (footprint A) := by
  have ho : IsOpen (strip A.h) :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  let := ho.locallyCompactSpace
  have sc : IsSigmaCompact (strip A.h) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hk, he⟩ := sc.image_of_continuousOn A.hol.continuousOn
  change MeasurableSet (OnePoint.some ⁻¹' (A.g '' strip A.h))
  rw [← he, Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun i => ((hk i).isClosed.preimage OnePoint.continuous_coe).measurableSet

/-- Sum the areas by integrating over the disjoint union. -/
theorem cylinder_sum {ι : Type} [Fintype ι] (A : ι → Cylinder P)
    (dis : ∀ i j, i ≠ j → Disjoint (A i).region (A j).region)
    (q : Q P) (unit : area q = 1) :
    (∑ i, (A i).qArea q) ≤ 1 ∧
      ((∀ᵐ z : ℂ, ∃ i, (z : Y) ∈ (A i).region) → (∑ i, (A i).qArea q) = 1) := by
  have hi : Integrable (fun z : ℂ => ‖coeff q z‖) := by
    by_contra h
    unfold area at unit
    rw [integral_undef h] at unit
    exact zero_ne_one unit
  have eq : (∫ z : ℂ in ⋃ i ∈ Finset.univ, footprint (A i), ‖coeff q z‖) =
      ∑ i, (A i).qArea q := by
    apply integral_biUnion_finset Finset.univ (s := fun i => footprint (A i))
      (fun i _ => measurable_footprint _) _ (fun _ _ => hi.integrableOn)
    intro i _ j _ ne
    exact (dis i j ne).preimage OnePoint.some
  rw [← eq]
  constructor
  · exact (setIntegral_le_integral hi (Eventually.of_forall fun z => norm_nonneg _)).trans_eq unit
  · intro full
    have hu : (⋃ i ∈ Finset.univ, footprint (A i)) =ᵐ[volume] (Set.univ : Set ℂ) := by
      filter_upwards [full] with z hz
      constructor
      · exact fun _ => mem_univ _
      · obtain ⟨i, h⟩ := hz
        exact fun _ => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [setIntegral_congr_set hu, setIntegral_univ]
    exact unit

/-- Restrict the modulus vector to its positive support, without assuming
irreducibility or discarding a component of a positive matrix entry. -/
theorem support_vector (Γ : StableMulticurve B n) :
    ∃ (r : ℝ≥0) (m : ℕ) (e : Fin m ↪ Fin n) (v : Fin m → ℝ),
      (r : ℝ≥0∞) = Γ.radius ∧ 0 < m ∧ (∀ i, 0 < v i) ∧
        ∀ i, (r : ℝ) * v i ≤ ∑ j, Γ.matrix (e i) (e j) * v j := by
  classical
  let := Fin.pos_iff_nonempty.mp Γ.nonempty
  let C := Γ.matrix.map (algebraMap ℝ ℂ)
  obtain ⟨z,hz,rz⟩ := spectrum.exists_eNorm_eq_spectralRadius C
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
  let I := {i : Fin n // w i ≠ 0}
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw.2
  have : Nonempty I := ⟨⟨i,hi⟩⟩
  let b := (Fintype.equivFin I).symm
  let e := b.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨‖z‖₊, _, e, fun i => ‖w (e i)‖, rz, Fintype.card_pos,
    fun j => norm_pos_iff.mpr (b j).property, ?_⟩
  intro i
  have hv : (C *ᵥ w) (e i) = z * w (e i) := congrFun hw.apply_eq_smul _
  have zero : ∑ j : {j : Fin n // ¬ w j ≠ 0}, Γ.matrix (e i) j * ‖w j‖ = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [not_ne_iff.mp j.property]
  calc
    _ = ‖(C *ᵥ w) (e i)‖ := by rw [hv, norm_mul, coe_nnNorm]
    _ ≤ ∑ j, ‖C (e i) j * w j‖ := by
      rw [Matrix.mulVec, dotProduct]
      exact norm_sum_le _ _
    _ = ∑ j, Γ.matrix (e i) j * ‖w j‖ := by
      apply Finset.sum_congr rfl
      intro j _
      change ‖(Γ.matrix (e i) j : ℂ) * w j‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Γ.matrix_nonneg _ _)]
    _ = _ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => w j ≠ 0), zero, add_zero]
      exact (b.sum_comp (fun j : I => Γ.matrix (e i) j * ‖w j‖)).symm

end Strebel

namespace Strebel

variable {B : ThurstonMap Y} {n m : ℕ} (Γ : StableMulticurve B n)

/-- Annuli indexed by the *original* components of a column. Their
representatives on the sphere are transported to the chosen target core. -/
theorem lift_column (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f)
    (j : Fin n) (A : Cylinder B.P) (iso : CurveIsotopic B.P A.core (Γ.curve j)) :
    ∃ L : Set Y → Cylinder B.P,
      (∀ D ∈ Γ.lifts j, CurveIsotopic B.P (L D).core D ∧
        (L D).h = A.h ∧ (L D).c = (Γ.degree j D : ℝ) * A.c ∧
        ∀ z ∈ strip (L D).h, B.f ((L D).g z) = A.g z) ∧
      ∀ D ∈ Γ.lifts j, ∀ E ∈ Γ.lifts j, D ≠ E → Disjoint (L D).region (L E).region := by
  obtain ⟨u, v, hu, hv, lift, card⟩ := iso.symm.lift_components
  obtain ⟨L, info, dis⟩ :=
    External.annulus_sheets B.f hol B.fiber_finite B.covering_off_P B.mapsTo_P A
  have comp (D : Set Y) (hD : D ∈ Γ.lifts j) :=
    ((lift D).mp ((Γ.mem_lifts _ _).mp hD)).1
  refine ⟨fun D => L (v '' D), ?_, ?_⟩
  · intro D hD
    obtain ⟨core, height, circ, proj⟩ := info _ (comp D hD)
    obtain ⟨e⟩ := (Γ.essential j).1
    let y := e.symm 1
    have hy : u y.val ∈ A.core := hu ▸ Set.mem_image_of_mem u y.property
    refine ⟨core.symm ▸ (hv D).symm, height, ?_, proj⟩
    rw [circ _ hy, ← card, Γ.fiber_card _ _ hD _ y.property]
  · intro D hD E hE ne
    exact dis _ _ (comp D hD) (comp E hE) (v.injective.image_injective.ne ne)

open scoped Classical in
def entries (i j : Fin n) : Finset (Set Y) :=
  (Γ.lifts j).filter fun D => CurveIsotopic B.P D (Γ.curve i)

open scoped Classical in
theorem entry_mem (i j : Fin n) (D : Set Y) :
    D ∈ entries Γ i j ↔ D ∈ Γ.lifts j ∧ CurveIsotopic B.P D (Γ.curve i) :=
  Finset.mem_filter

/-- The support is not required to be closed under lifting. Only inverse
components which run between two supported classes enter the sums. -/
abbrev Slots (e : Fin m ↪ Fin n) :=
  Σ i : Fin m, Σ j : Fin m, ↥(entries Γ (e i) (e j))

theorem lift_family (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f)
    (e : Fin m ↪ Fin n) (A : Fin m → Cylinder B.P)
    (iso : ∀ i, CurveIsotopic B.P (A i).core (Γ.curve (e i)))
    (sep : ∀ i j, i ≠ j → Disjoint (A i).region (A j).region) :
    ∃ L : Slots Γ e → Cylinder B.P,
      (∀ a, CurveIsotopic B.P (L a).core (A a.1).core ∧
        (L a).h = (A a.2.1).h ∧
        (L a).c = (Γ.degree (e a.2.1) a.2.2.val : ℝ) * (A a.2.1).c ∧
        ∀ z ∈ strip (L a).h, B.f ((L a).g z) = (A a.2.1).g z) ∧
      ∀ a b, a ≠ b → Disjoint (L a).region (L b).region := by
  choose K info dis using fun j => lift_column Γ hol (e j) (A j) (iso j)
  refine ⟨fun a => K a.2.1 a.2.2.val, ?_, ?_⟩
  · rintro ⟨i,j,D,hD⟩
    obtain ⟨hd,hc⟩ := (entry_mem Γ _ _ _).mp hD
    obtain ⟨core, hh⟩ := info j D hd
    exact ⟨core.trans (hc.trans (iso i).symm), hh⟩
  · have maps (j : Fin m) (D : Set Y) (hD : D ∈ Γ.lifts (e j)) :
        MapsTo B.f (K j D).region (A j).region := by
      obtain ⟨_,height,_,proj⟩ := info j D hD
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨z, height ▸ hz, (proj z hz).symm⟩
    rintro ⟨i,j,D,hD⟩ ⟨k,l,E,hE⟩ ne
    obtain ⟨hd,hc⟩ := (entry_mem Γ _ _ _).mp hD
    obtain ⟨he,hf⟩ := (entry_mem Γ _ _ _).mp hE
    by_cases jl : j = l
    · subst l
      apply dis j D hd E he
      rintro rfl
      have ik : i = k := by
        by_contra h
        exact Γ.distinct _ _ (e.injective.ne h) (hc.symm.trans hf)
      subst k
      exact ne rfl
    · exact Set.disjoint_left.mpr fun _ hx hy =>
        Set.disjoint_left.mp (sep j l jl) (maps j D hd hx) (maps l E he hy)

end Strebel

namespace Strebel
variable {P : Set Y}

theorem coeff_analytic (hp : P.Finite) (q : Q P) {z : ℂ} (hz : (z : Y) ∉ P) :
    AnalyticAt ℂ (coeff q) z := by
  have pol : AnalyticAt ℂ (fun t => q.val.eval t) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall fun _ => q.val.differentiable _)
  have den := (nodes hp).analyticAt_prod (𝕜 := ℂ) (c := z)
    (f := fun a t => t - a) (fun _ _ => analyticAt_id.sub analyticAt_const)
  have nz : (∏ a ∈ nodes hp, fun t => t - a) z ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun a ha =>
      sub_ne_zero.mpr fun eq => hz ((mem_nodes hp _).mp (eq.symm ▸ ha))
  apply (pol.div den nz).congr
  filter_upwards with t
  rw [Pi.div_apply, Finset.prod_apply, coeff_nodes hp]

theorem strip_open (h : ℝ) : IsOpen (strip h) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

/-- An analytic strip coordinate in the finite affine chart. -/
theorem chart_analytic (A : Cylinder P) {z : ℂ} (hz : z ∈ strip A.h) (fin : A.g z ≠ ∞) :
    AnalyticAt ℂ (south ∘ A.g) z := by
  have ct := A.hol.continuousOn.continuousAt ((strip_open _).mem_nhds hz)
  have openSouth : ∀ᶠ w in 𝓝 z, A.g w ∈ south.source :=
    ct.tendsto.eventually (south.open_source.mem_nhds (by rwa [south_source]))
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(strip_open _).mem_nhds hz, openSouth] with w hw hs
  have h := ((inCharts (f := A.g) (p := w) (q := ((0 : ℂ) : Y))
    (mem_chart_source ℂ w) (by rwa [chart_coe])).mp
      (A.hol.mdifferentiableAt ((strip_open _).mem_nhds hw))).2
  rw [chart_coe] at h
  exact h

/-- A vertical interval in the strip embeds, since deck translations
only change the real part. -/
theorem cylinder_infinite (A : Cylinder P) : A.region.Infinite := by
  let I := Set.Ioo (-(A.h / 2)) (A.h / 2)
  have hi : I.Infinite := Set.Ioo_infinite (neg_lt_self (half_pos A.hpos))
  let u : ℝ → ℂ := fun t => t * Complex.I
  have hu (r : ℝ) (hr : r ∈ I) : u r ∈ strip A.h := by
    change |(u r).im| < _
    simpa [u, abs_lt] using (show -(A.h / 2) < r ∧ r < A.h / 2 from hr)
  have inj : Set.InjOn (A.g ∘ u) I := by
    intro r hr t ht eq
    obtain ⟨k, hk⟩ := (A.embedded _ (hu _ hr) _ (hu _ ht)).mp eq
    simpa [u] using congrArg Complex.im hk
  apply (hi.image inj).mono
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨_, hu r hr, rfl⟩

theorem project_coe {z : Y} (hz : z ≠ ∞) : (south z : Y) = z :=
  south.left_inv (by rwa [south_source])

/-- Differentiate the homothety on the source and the commuting
triangle on the target. The factor relating the two forms is the
square of the scale in the straight subcylinder. -/
theorem flat_germ (q : Q P) {R : Y → Y} (rat : RationalOnSphere R)
    (A T D : Cylinder P) (a : A.horizontal q) (t : T.horizontal q)
    {s b : ℂ} (ns : s ≠ 0)
    (incl : ∀ z ∈ strip D.h, s * z + b ∈ strip A.h ∧ D.g z = A.g (s * z + b))
    (height : D.h = T.h) (proj : ∀ z ∈ strip D.h, R (D.g z) = T.g z)
    {z : ℂ} (hz : z ∈ strip D.h) (dn : D.g z ≠ ∞) (tn : R (D.g z) ≠ ∞) :
    let w := south (D.g z)
    deriv (south ∘ D.g) z ≠ 0 ∧
      coeff q w = s^2 * coeff q (affine R w) * deriv (affine R) w ^ 2 := by
  let d := south ∘ D.g
  let u := fun x => s * x + b
  have du : HasDerivAt u s z := by
    simpa [u] using (((hasDerivAt_id' z).const_mul s).add_const b)
  have az : A.g (u z) ≠ ∞ := by rw [← (incl z hz).2]; exact dn
  have dz := chart_analytic D hz dn
  have bz : AnalyticAt ℂ (south ∘ A.g) (u z) := chart_analytic A (incl z hz).1 az
  have rz := affine_analytic rat.mdifferentiable (d z) (by
    change R (south (D.g z) : Y) ≠ ∞
    rw [project_coe dn]
    exact tn)
  have eqA : d =ᶠ[𝓝 z] (south ∘ A.g) ∘ u := by
    filter_upwards [(strip_open _).mem_nhds hz] with w hw
    exact congrArg south (incl w hw).2
  have eqT : south ∘ T.g =ᶠ[𝓝 z] affine R ∘ d := by
    have ct := D.hol.continuousOn.continuousAt ((strip_open _).mem_nhds hz)
    filter_upwards [(strip_open _).mem_nhds hz, ct.tendsto.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds dn)] with w hw hn
    simp only [affine, d, Function.comp_apply, project_coe (show D.g w ≠ ∞ from hn), proj w hw]
  have ha : coeff q (d z) * deriv d z ^ 2 = s^2 := by
    rw [eqA.deriv_eq, deriv_comp _ bz.differentiableAt du.differentiableAt, du.deriv,
      eqA.self_of_nhds, mul_pow, ← mul_assoc]
    change coeff q (south (A.g (u z))) * deriv (south ∘ A.g) (u z) ^ 2 * _ = _
    rw [a _ (incl z hz).1 az, one_mul]
  have ht := t z (height ▸ hz) (by rwa [← proj z hz])
  change coeff q ((south ∘ T.g) z) * _ = _ at ht
  rw [eqT.deriv_eq, deriv_comp _ rz.differentiableAt dz.differentiableAt,
      eqT.self_of_nhds, Function.comp_apply, mul_pow, ← mul_assoc] at ht
  have nd : deriv d z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide), mul_zero] at ha
    exact pow_ne_zero 2 ns ha.symm
  refine ⟨nd, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 nd)
  change coeff q (d z) * deriv d z ^ 2 =
    s ^ 2 * coeff q (affine R (d z)) * deriv (affine R) (d z) ^ 2 * deriv d z ^ 2
  rw [ha, mul_assoc (s^2) _ _, mul_assoc (s^2) _ _, ht, mul_one]

/-- Continue the equality from the straight subcylinder across the
complement of a finite exceptional set. -/
theorem continue_flat_pull (hp : P.Finite) (q : Q P)
    {R : Y → Y} (rat : RationalOnSphere R) (fib : ∀ y, (R ⁻¹' {y}).Finite)
    (A T D : Cylinder P) (a : A.horizontal q) (t : T.horizontal q)
    (ds : D.straightIn A) (height : D.h = T.h)
    (proj : ∀ z ∈ strip D.h, R (D.g z) = T.g z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z : ℂ in cofinite,
      coeff q z = c * coeff q (south (R ↑z)) * localDeriv R ↑z ^ 2 := by
  obtain ⟨s,b,hs,_,incl⟩ := ds
  have ns := Complex.ofReal_ne_zero.mpr (abs_pos.mp hs)
  refine ⟨(s : ℂ) ^ 2, pow_ne_zero 2 ns, ?_⟩
  let E := P ∪ {∞} ∪ R ⁻¹' (P ∪ {∞})
  have he : E.Finite :=
    (hp.union (finite_singleton _)).union ((hp.union (finite_singleton _)).preimage' fun y _ => fib y)
  let U := (OnePoint.some ⁻¹' E)ᶜ
  have hf : (OnePoint.some ⁻¹' E).Finite := he.preimage OnePoint.coe_injective.injOn
  have connected : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hf.countable).2
  have dn {p : Y} (h : p ∉ E) : p ≠ ∞ := fun e => h (Or.inl (Or.inr e))
  have tn {p : Y} (h : p ∉ E) : R p ≠ ∞ := fun e => h (Or.inr (Or.inr e))
  let g := fun w => (s : ℂ)^2 * coeff q (affine R w) * deriv (affine R) w ^ 2
  have lhs : AnalyticOnNhd ℂ (coeff q) U :=
    fun _ h => coeff_analytic hp q (fun h' => h (Or.inl (Or.inl h')))
  have rhs : AnalyticOnNhd ℂ g U := by
    intro w hw
    have ra := affine_analytic rat.mdifferentiable w (tn hw)
    have miss : (affine R w : Y) ∉ P := by
      rw [affine, project_coe (tn hw)]
      exact fun h => hw (Or.inr (Or.inl h))
    exact (analyticAt_const.mul ((coeff_analytic hp q miss).comp ra)).mul (ra.deriv.pow 2)
  obtain ⟨_, ⟨z,hz,rfl⟩, good⟩ := (cylinder_infinite D).exists_notMem_finite he
  let d := south ∘ D.g
  have dz : d z ∈ U := by
    change (south (D.g z) : Y) ∉ E
    rwa [project_coe (dn good)]
  have germ := fun w hw (he' : D.g w ∉ E) =>
    flat_germ q rat A T D a t ns incl height proj (z := w) hw (dn he') (tn he')
  have op : 𝓝 (d z) ≤ Filter.map d (𝓝 z) := by
    apply (chart_analytic D hz (dn good)).eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro h
    have eq : d =ᶠ[𝓝 z] fun _ => d z := h
    exact (germ z hz good).1 (eq.deriv_eq.trans (deriv_const _ _))
  have around : coeff q =ᶠ[𝓝 (d z)] g := by
    apply Eventually.filter_mono op
    rw [eventually_map]
    have ct := D.hol.continuousOn.continuousAt ((strip_open _).mem_nhds hz)
    filter_upwards [(strip_open _).mem_nhds hz, ct.tendsto.eventually
      (he.isClosed.isOpen_compl.mem_nhds good)] with w hw h
    exact (germ w hw h).2
  have eq := lhs.eqOn_of_preconnected_of_eventuallyEq rhs connected dz around
  have all : ∀ᶠ z in cofinite, z ∈ U := by
    rw [eventually_cofinite]
    exact hf.subset fun z hz => not_not.mp hz
  filter_upwards [all] with w hw
  have loc : localDeriv R w = deriv (affine R) w := by
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp (tn hw)
    unfold localDeriv
    rw [chart_coe, south_coe, ← hy, chart_coe]
    rfl
  rw [loc]
  exact eq hw

end Strebel

namespace Strebel

variable {P : Set Y}

/-- The real Jacobian of multiplication by a complex scalar. -/
theorem complex_jacobian (z : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ z).restrictScalars ℝ).det = ‖z‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.normSq_apply]

def rectangle (A : Cylinder P) : Set ℂ :=
  {z | z.re ∈ Set.Ico 0 A.c ∧ z ∈ strip A.h}

theorem rect_measure (A : Cylinder P) :
    MeasurableSet (rectangle A) ∧ (volume (rectangle A)).toReal = A.h * A.c := by
  let U := Set.Ico 0 A.c ×ˢ Set.Ioo (-(A.h/2)) (A.h/2)
  have hm : MeasurableSet U := measurableSet_Ico.prod measurableSet_Ioo
  have he : rectangle A = Complex.measurableEquivRealProd ⁻¹' U := by
    ext z
    simp [rectangle, U, strip, abs_lt]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet]
  refine ⟨Complex.measurableEquivRealProd.measurable hm, ?_⟩
  change ((volume.prod volume) (Set.Ico 0 A.c ×ˢ Set.Ioo (-(A.h/2)) (A.h/2))).toReal = _
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero,
    show A.h/2 - -(A.h/2) = A.h by ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal A.cpos.le,
    ENNReal.toReal_ofReal A.hpos.le, mul_comm]

theorem rect_injective (A : Cylinder P) : InjOn A.g (rectangle A) := by
  intro z hz w hw eq
  obtain ⟨k,hk⟩ := (A.embedded z hz.2 w hw.2).mp eq
  have re : z.re - k • A.c = w.re := by
    rw [hk]
    simp [zsmul_eq_mul]
  obtain ⟨m,_,uniq⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos z.re 0
  have hm : k = m := uniq _ (by dsimp only; rw [re, zero_add]; exact hw.1)
  have h0 : 0 = m := uniq _ (by dsimp only; rw [zero_smul, sub_zero, zero_add]; exact hz.1)
  simpa [hm.trans h0.symm] using hk

def removed (A : Cylinder P) := rectangle A ∩ A.g ⁻¹' {∞}

theorem removed_singleton (A : Cylinder P) : (removed A).Subsingleton :=
  fun _ hz _ hw => rect_injective A hz.1 hw.1
    ((show A.g _ = ∞ from hz.2).trans (show A.g _ = ∞ from hw.2).symm)

theorem region_eq (A : Cylinder P) :
    (south ∘ A.g) '' (rectangle A \ removed A) = footprint A := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w, hw.1.2, (project_coe fun h => hw.2 ⟨hw.1,h⟩).symm⟩
  · rintro ⟨w,hw,eq⟩
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico A.cpos w.re 0
    let u := w - (k : ℂ) * (A.c : ℂ)
    have hr : u ∈ rectangle A := by
      constructor
      · simpa [u,zsmul_eq_mul] using hk
      · simpa [strip,u] using hw
    have hu : A.g u = (z : Y) := by
      rw [← eq]
      apply (A.embedded _ hr.2 _ hw).mpr
      exact ⟨-k, by simp [u, sub_eq_add_neg]⟩
    refine ⟨u, ⟨hr, fun h => ?_⟩, by rw [Function.comp_apply,hu,south_coe]⟩
    exact OnePoint.coe_ne_infty z (hu.symm.trans h.2)

/-- Flat area in strip coordinates. Use a half-open fundamental rectangle
and remove at most one preimage of the pole of the affine chart. -/
theorem horizontal_area (q : Q P) (A : Cylinder P) (ha : A.horizontal q) :
    A.qArea q = A.h * A.c := by
  let S := rectangle A \ removed A
  let f := south ∘ A.g
  let F := fun z : ℂ => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hm : MeasurableSet S :=
    (rect_measure A).1.diff (removed_singleton A).countable.measurableSet
  have nz : ∀ z ∈ S, A.g z ≠ ∞ := fun _ hz h => hz.2 ⟨hz.1,h⟩
  have inj : Set.InjOn f S := by
    intro z hz w hw h
    apply rect_injective A hz.1 hw.1
    exact (project_coe (nz z hz)).symm.trans
      ((congrArg OnePoint.some h).trans (project_coe (nz w hw)))
  have hf : ∀ z ∈ S, HasFDerivWithinAt f (F z) S z := by
    intro z hz
    exact ((chart_analytic A hz.1.2 (nz z hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  change (∫ z in footprint A, ‖coeff q z‖) = _
  rw [← region_eq, integral_image_eq_integral_abs_det_fderiv_smul volume hm hf inj]
  calc
    _ = ∫ _ : ℂ in S, (1 : ℝ) := by
      apply setIntegral_congr_fun hm
      intro z hz
      change |(F z).det| • ‖coeff q (f z)‖ = (1 : ℝ)
      rw [smul_eq_mul, show (F z).det = ‖deriv f z‖^2 from complex_jacobian _,
        abs_of_nonneg (sq_nonneg _), mul_comm, ← norm_pow, ← norm_mul]
      change ‖coeff q (south (A.g z)) * deriv (south ∘ A.g) z ^ 2‖ = (1 : ℝ)
      rw [ha z hz.1.2 (nz z hz), norm_one]
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      unfold S
      rw [measure_sdiff_null ((removed_singleton A).measure_zero volume)]
      exact (rect_measure A).2

end Strebel

namespace Strebel
open scoped NNReal
variable {B : ThurstonMap Y} {n m : ℕ} (Γ : StableMulticurve B n)

/-- The matrix sub-sum with rows and columns in the support gives exactly
the sum of the moduli of those cylinders, weighted by squared circumferences. -/
theorem slot_sum (e : Fin m ↪ Fin n) (v : Fin m → ℝ) (s : ℝ)
    (A : Fin m → Cylinder B.P) (modul : ∀ i, (A i).modulus = s * v i)
    (L : Slots Γ e → Cylinder B.P)
    (height : ∀ a, (L a).h = (A a.2.1).h)
    (circ : ∀ a, (L a).c = (Γ.degree (e a.2.1) a.2.2.val : ℝ) * (A a.2.1).c) :
    (∑ a, (L a).modulus * (A a.1).c ^ 2) =
      ∑ i, s * (∑ j, Γ.matrix (e i) (e j) * v j) * (A i).c ^ 2 := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hmat : Γ.matrix (e i) (e j) =
      ∑ D : ↥(entries Γ (e i) (e j)), (1 : ℝ) / (Γ.degree (e j) D.val : ℝ) :=
    (Finset.sum_coe_sort _ (fun D => (1 : ℝ) / (Γ.degree (e j) D : ℝ))).symm
  rw [hmat, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro D _
  simp only [Cylinder.modulus, height, circ]
  have h := modul j
  unfold Cylinder.modulus at h
  rw [div_mul_eq_div_div_swap, h]
  ring

/-- An affine piece between horizontal annuli would pull the form back
to a scalar multiple. Its pole set then contradicts the two successive
ramification counts from §3. -/
theorem no_straight (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f)
    (hyp : B.HyperbolicOrbifold) (q : Q B.P) (unit : area q = 1)
    (A T D : Cylinder B.P) (a : A.horizontal q) (t : T.horizontal q)
    (height : D.h = T.h) (proj : ∀ z ∈ strip D.h, B.f (D.g z) = T.g z) :
    ¬ D.straightIn A := by
  intro ds
  have rat := rationalOnSphere_of_mdifferentiable hol (B.fiber_finite ∞)
  obtain ⟨c,hc,pull⟩ := continue_flat_pull B.pcf q rat B.fiber_finite A T D a t ds height proj
  have pre : B.f ⁻¹' poles q ⊆ poles q ∪ {x | 1 < B.localDegree x} := by
    intro x h
    by_cases crit : 1 < B.localDegree x
    · exact Or.inr crit
    obtain ⟨U,hU,inj⟩ := injective_sheet B crit
    exact Or.inl (pull_pole_unramified rat B.pcf B.pcf q q hc pull hU inj h)
  have hnorm : dhNorm (P := B.P) q ≠ 0 := by unfold dhNorm; rw [unit]; norm_num
  have four := four_poles (P := B.P) B.pcf q hnorm
  have rh := Ramification.sum_of_square B (b := Homeomorph.refl Y) positiveId hol (fun _ => rfl)
  exact no_double_equality_of_sum B rh hyp (poles_subset q) (poles_subset q) four pre
    (pre.trans (union_subset_union_left _ (poles_subset q)))

/-- The sum inequality. Restrict to positive weights before applying
Jenkins–Strebel. In the hyperbolic case equality is excluded using any
one of the counted cylinders, which need not be a maximal cylinder. -/
theorem comparison (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f)
    (e : Fin m ↪ Fin n) (hm : 0 < m)
    (r : ℝ) (v : Fin m → ℝ) (hv : ∀ i, 0 < v i)
    (grow : ∀ i, r * v i ≤ ∑ j, Γ.matrix (e i) (e j) * v j) :
    r ≤ 1 ∧ (B.HyperbolicOrbifold → r < 1) := by
  classical
  let Δ : Multicurve B.P m :=
    { nonempty := hm
      curve := fun i => Γ.curve (e i)
      essential := fun i => Γ.essential (e i)
      disjoint := fun i j ne => Γ.disjoint _ _ (e.injective.ne ne)
      distinct := fun i j ne => Γ.distinct _ _ (e.injective.ne ne) }
  obtain ⟨q, ⟨unit,closed,A,s,hs,info,sep,full⟩, _⟩ :=
    proposition_4_2 B.pcf Δ v hv
  have scale (i : Fin m) : (A i).modulus = s * v i := (info i).2.2
  have sum := (cylinder_sum A sep q unit).2 full
  obtain ⟨L, prop, dis⟩ := lift_family Γ hol e A (fun i => (info i).2.1) sep
  let w (a : Slots Γ e) := (L a).modulus * (A a.1).c ^ 2
  have low : r ≤ ∑ a, w a := by
    change r ≤ ∑ a, (L a).modulus * (A a.1).c ^ 2
    rw [slot_sum Γ e v s A scale L (fun a => (prop a).2.1) (fun a => (prop a).2.2.1)]
    calc
      _ = r * ∑ i, (A i).qArea q := by rw [sum, mul_one]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have flat := horizontal_area q (A i) (info i).1.1
        have cp := (A i).cpos
        have eq : r * (A i).qArea q = s * (r * v i) * (A i).c ^ 2 := by
          rw [flat, mul_left_comm s, ← scale, Cylinder.modulus]
          field_simp
        exact eq.trans_le (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (grow i) hs.le) (sq_nonneg _))
  have up := (cylinder_sum L dis q unit).1
  have gr (a : Slots Γ e) :=
    proposition_4_3 B.pcf q closed (A a.1) (L a) (info a.1).1 (prop a).1
  have bnd : ∀ a ∈ Finset.univ, w a ≤ (L a).qArea q := fun a _ => (gr a).1
  have pack := Finset.sum_le_sum bnd
  refine ⟨low.trans (pack.trans up), ?_⟩
  intro hyp
  by_contra! ge
  have eq := le_antisymm pack (up.trans (ge.trans low))
  have nonempty : Nonempty (Slots Γ e) := by
    by_contra h
    let := not_nonempty_iff.mp h
    have : (1 : ℝ) ≤ 0 := by simpa using ge.trans low
    exact (not_le_of_gt zero_lt_one) this
  obtain ⟨a⟩ := nonempty
  have he := (Finset.sum_eq_sum_iff_of_le bnd).mp eq a (Finset.mem_univ _)
  exact no_straight hol hyp q unit _ _ (L a) (info a.1).1.1 (info a.2.1).1.1
    (prop a).2.1 (prop a).2.2.2 ((gr a).2 he.symm)

end Strebel

open scoped NNReal ENNReal in
/-- Theorem 4.1, pp. 274–275. The argument on positive support works
without stability of that subfamily or irreducibility of the matrix. -/
theorem theorem_4_1 (B : ThurstonMap Y) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f)
    {n : ℕ} (Γ : StableMulticurve B n) :
    Γ.radius ≤ 1 ∧ (B.HyperbolicOrbifold → Γ.radius < 1) := by
  obtain ⟨r,m,e,v,eq,hm,hv,grow⟩ := Strebel.support_vector Γ
  obtain ⟨le,lt⟩ := Strebel.comparison Γ hol e hm r v hv grow
  rw [← eq]
  exact ⟨ENNReal.coe_le_one_iff.mpr (NNReal.coe_le_coe.mp le), fun hyp =>
    ENNReal.coe_lt_one_iff.mpr (NNReal.coe_lt_coe.mp (lt hyp))⟩
/-- Pass from the strict spectral bound in 4.1 to the actual positive
vectors required by v3. No irreducibility assumption is made. -/
theorem rationalWeights_of_theorem_4_1 : RationalWeights := by
  intro B hyp hol
  exact (noObstruction_iff_strict_weights B).mp
    ((noObstruction_iff B).mpr fun _ Γ => (theorem_4_1 B hol Γ).2 hyp)

end
end Surface
