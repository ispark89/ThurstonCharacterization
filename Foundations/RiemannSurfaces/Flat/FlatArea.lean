/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticNodes

@[expose] public section
open Surface Surface.FiniteType
/-! # Area under the pullback of a quadratic differential

Partition a parametrized region using a finite cover by coordinates.
The same calculation bounds arbitrary finite chart packings, ensuring
that the real supremum in the definition of area is meaningful. -/

open Surface Thurston Thurston.Sphere Set MeasureTheory Filter Topology
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The nonnegative square root of the absolute coefficient of the
pullback to a strip. In the affine model no value is prescribed over ∞. -/
def _root_.Surface.FiniteType.Presentation.IsDensity : (M : Presentation X) → {P : Set X} →
    M.Form P → Cylinder P → (ℂ → ℝ) → Prop
  | @Presentation.charts X t c, _, q, B, ρ =>
    ∀ z ∈ strip B.h, ∀ e : Coordinate X, B.g z ∈ e.val.source →
      (ρ z)^2 = ‖q.coeff e (e.val (B.g z))‖ * ‖deriv (e.val ∘ B.g) z‖^2
  | .polynomial, _, q, B, ρ =>
    ∀ z ∈ strip B.h, B.g z ≠ OnePoint.infty →
      (ρ z)^2 = ‖SphereQuadratic.coeff q (south (B.g z))‖ * ‖deriv (south ∘ B.g) z‖^2

variable {P : Set X}

private theorem strip_open (B : Cylinder P) : IsOpen (strip B.h) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private theorem rect_meas (B : Cylinder P) : MeasurableSet (flatRect B) :=
  (strip_open B).measurableSet.inter (measurableSet_Ioo.preimage Complex.continuous_re.measurable)

private theorem rect_inj (B : Cylinder P) : InjOn B.g (flatRect B) := by
  intro z hz w hw eq
  obtain ⟨k,hk⟩ := (B.embedded z hz.1 w hw.1).mp eq
  have re : z.re - k • B.c = w.re := by rw [hk]; simp [zsmul_eq_mul]
  obtain ⟨m,_,uniq⟩ := existsUnique_sub_zsmul_mem_Ico B.cpos z.re 0
  have hm : k = m := uniq _ (by dsimp only; rw [re, zero_add]; exact Ioo_subset_Ico_self hw.2)
  have h0 : 0 = m := uniq _ (by dsimp only; rw [zero_smul, sub_zero, zero_add]; exact Ioo_subset_Ico_self hz.2)
  simpa [hm.trans h0.symm] using hk

private theorem change_area {s : Set ℂ} {f : ℂ → ℂ} {r t : ℂ → ℝ}
    (ms : MeasurableSet s) (df : ∀ z ∈ s, DifferentiableAt ℂ f z) (inj : InjOn f s)
    (eq : ∀ z ∈ s, r z = t (f z) * ‖deriv f z‖^2)
    (int : IntegrableOn t (f '' s)) :
    IntegrableOn r s ∧ (∫ z in s, r z) = ∫ z in f '' s, t z := by
  let F := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hf : ∀ z ∈ s, HasFDerivWithinAt f (F z) s z := fun z hz =>
    ((df z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have e : EqOn (fun z => |(F z).det| • t (f z)) r s := by
    intro z hz
    have det : (F z).det = ‖deriv f z‖^2 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
        ← Complex.normSq_eq_norm_sq]
      simp [F,LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        Complex.normSq_apply]
    dsimp only
    rw [eq z hz,det,abs_of_nonneg (sq_nonneg _), smul_eq_mul,mul_comm]
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms hf inj] at int
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ms hf inj]
  exact ⟨int.congr_fun e ms,setIntegral_congr_fun ms e.symm⟩


variable [IsManifold 𝓘(ℂ) ω X]

private theorem chart_deriv {g : ℂ → X} {z : ℂ} (dg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (e : Coordinate X) (hz : g z ∈ e.val.source) : DifferentiableAt ℂ (e.val ∘ g) z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hz).comp z dg)

private theorem pack {n : ℕ} (a : Fin n → Coordinate X)
    (q : QuadraticDifferential P) {s : Set ℂ} {g : ℂ → X} {r : ℂ → ℝ}
    (cover : ∀ z ∈ s, ∃ i, g z ∈ (a i).val.source) (ms : MeasurableSet s) (dg : ∀ z ∈ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (j : InjOn g s) (eq : ∀ z ∈ s, ∀ e : Coordinate X, g z ∈ e.val.source →
      r z = ‖q.coeff e (e.val (g z))‖ * ‖deriv (e.val ∘ g) z‖^2) :
    IntegrableOn r s ∧ ∃ t : Fin n → Set ℂ,
      (∀ i, MeasurableSet (t i) ∧ t i ⊆ (a i).val.target ∧ (a i).val.symm '' t i ⊆ g '' s) ∧
      (∀ i k, i ≠ k → Disjoint ((a i).val.symm '' t i) ((a k).val.symm '' t k)) ∧
      (∫ z in s, r z) = ∑ i, ∫ w in t i, ‖q.coeff (a i) w‖ := by
  let U (i : Fin n) := s ∩ interior (g ⁻¹' (a i).val.source)
  let V := disjointed U
  have sub (i) : V i ⊆ U i := disjointed_subset U i
  have ss (i) : V i ⊆ s := (sub i).trans inter_subset_left
  have src (i) {z} (h : z ∈ V i) : g z ∈ (a i).val.source := (show z ∈ g ⁻¹' (a i).val.source from interior_subset (sub i h).2)
  have mu (i) : MeasurableSet (U i) := ms.inter isOpen_interior.measurableSet
  have m (i) : MeasurableSet (V i) := by
    unfold V
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (mu i).diff (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => mu l)
  have cov : (⋃ i, V i) = s := by
    refine Subset.antisymm (iUnion_subset ss) ?_
    rw [show (⋃ i, V i) = ⋃ i, U i from iUnion_disjointed]
    intro z hz
    obtain ⟨i,h⟩ := cover z hz
    exact mem_iUnion.mpr ⟨i,hz,mem_interior_iff_mem_nhds.mpr
      ((dg z hz).continuousAt ((a i).val.open_source.mem_nhds h))⟩
  let f (i : Fin n) := (a i).val ∘ g
  let t (i) := f i '' V i
  have tgt (i) : t i ⊆ (a i).val.target := image_subset_iff.mpr fun _ h => (a i).val.map_source (src i h)
  have di (i) (z) (hz : z ∈ V i) : DifferentiableAt ℂ (f i) z :=
    chart_deriv (dg z (ss i hz)) _ (src i hz)
  have ji (i) : InjOn (f i) (V i) := (a i).val.injOn.comp (j.mono (ss i)) (fun _ h => src i h)
  have im (i) : (a i).val.symm '' t i = g '' V i := by
    unfold t
    rw [image_image]
    exact Set.image_congr fun _ h => (a i).val.left_inv (src i h)
  have val (i) := change_area (r := r) (m i) (di i) (ji i) (t := fun w => ‖q.coeff (a i) w‖)
    (fun z hz => eq z (ss i hz) _ (src i hz)) ((q.integrable _).mono_set (tgt i))
  refine ⟨cov ▸ integrableOn_finite_iUnion.mpr (fun i => (val i).1),t,fun i =>
    ⟨(m i).image_of_continuousOn_injOn (fun z hz => (di i z hz).continuousAt.continuousWithinAt)
      (ji i),tgt i,by rw [im]; exact image_mono (ss i)⟩,?_,?_⟩
  · intro i k ne
    rw [im, im]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    have wz := j (ss k hw) (ss i hz) e
    exact Set.disjoint_left.mp (disjoint_disjointed U ne) hz (wz ▸ hw)
  · rw [← cov, integral_iUnion_fintype m (disjoint_disjointed U) (fun i => (val i).1)]
    exact Finset.sum_congr rfl fun i _ => (val i).2


/-- An injectively parametrized measurable flat region taking values in
a compact subset of a Riemann surface has finite coordinate area.
Only the image needs a finite chart cover; the ambient surface itself
may be noncompact, as in a cyclic cover. This is the same chart packing
used for the cylinder area formula. -/
theorem integrableOn_of_compact_image (q : QuadraticDifferential P)
    {K : Set X} (kc : IsCompact K) {s : Set ℂ} {g : ℂ → X} {r : ℂ → ℝ}
    (ms : MeasurableSet s) (maps : MapsTo g s K)
    (dg : ∀ z ∈ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (inj : InjOn g s) (eq : ∀ z ∈ s, ∀ e : Coordinate X, g z ∈ e.val.source →
      r z = ‖q.coeff e (e.val (g z))‖ * ‖deriv (e.val ∘ g) z‖^2) :
    IntegrableOn r s := by
  obtain ⟨F,_,sub⟩ := kc.elim_nhds_subcover (fun x : X => (chartAt ℂ x).source)
    (fun x _ => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ x))
  let e := Fintype.equivFin ↥F
  let a : Fin (Fintype.card ↥F) → Coordinate X := fun i =>
    ⟨chartAt ℂ (e.symm i).val,chart_mem_atlas _ _⟩
  have cover (z : ℂ) (hz : z ∈ s) : ∃ i, g z ∈ (a i).val.source := by
    obtain ⟨y,hy,src⟩ := mem_iUnion₂.mp (sub (maps hz))
    exact ⟨e ⟨y,hy⟩,by simpa [a] using src⟩
  exact (pack a q cover ms dg inj eq).1


private theorem pack_bound {n : ℕ} (a : Fin n → Coordinate X) (cover : ∀ x : X, ∃ i, x ∈ (a i).val.source)
    (q : QuadraticDifferential P) {m : ℕ} (e : Fin m → Coordinate X) (s : Fin m → Set ℂ)
    (ms : ∀ j, MeasurableSet (s j)) (inc : ∀ j, s j ⊆ (e j).val.target)
    (dis : ∀ i k, i ≠ k → Disjoint ((e i).val.symm '' s i) ((e k).val.symm '' s k)) :
    (∑ j, ∫ z in s j, ‖q.coeff (e j) z‖) ≤ ∑ i, ∫ z in (a i).val.target, ‖q.coeff (a i) z‖ := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have eq (j) (z) (hz : z ∈ s j) (u : Coordinate X) (h : (e j).val.symm z ∈ u.val.source) :
      ‖q.coeff (e j) z‖ = ‖q.coeff u (u.val ((e j).val.symm z))‖ * ‖deriv (u.val ∘ (e j).val.symm) z‖^2 := by
    have ez := inc j hz
    by_cases bad : (e j).val.symm z ∈ P
    · rw [q.zero_off _ _ (.inr bad),q.zero_off _ _ (.inr (by rwa [u.val.left_inv h])),
        norm_zero,zero_mul]
    have d := q.overlap (e j) u _ ((e j).val.map_target ez) h bad
    rw [(e j).val.right_inv ez] at d
    rw [d,norm_mul,norm_pow]
  choose t ht _ eqt using fun j => (pack a q (fun z _ => cover ((e j).val.symm z)) (ms j)
    (fun _ h => mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (e j).property (inc j h))
    ((e j).val.symm.injOn.mono (inc j)) (eq j)).2
  simp_rw [eqt]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have sd : Pairwise (Function.onFun Disjoint (fun j => t j i)) := by
    intro j l ne
    apply Set.disjoint_left.mpr
    intro w hw hu
    exact Set.disjoint_left.mp (dis j l ne)
      ((ht j i).2.2 ⟨w,hw,rfl⟩) ((ht l i).2.2 ⟨w,hu,rfl⟩)
  rw [← integral_iUnion_fintype (fun j => (ht j i).1) sd
    (fun j => (q.integrable (a i)).mono_set (ht j i).2.1)]
  exact setIntegral_mono_set (q.integrable (a i)) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (fun _ h => iUnion_subset (fun j => (ht j i).2.1) h))

omit [IsManifold 𝓘(ℂ) ω X] in
private theorem finite_atlas [CompactSpace X] :
    ∃ n : ℕ, ∃ a : Fin n → Coordinate X, ∀ x : X, ∃ i, x ∈ (a i).val.source := by
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ x))
  let e := Fintype.equivFin ↥s
  refine ⟨_,fun i => ⟨chartAt ℂ (e.symm i).val,chart_mem_atlas _ _⟩,fun x => ?_⟩
  obtain ⟨y,h,hy⟩ := mem_iUnion₂.mp (show x ∈ ⋃ y ∈ s, (chartAt ℂ y).source by rw [hs]; trivial)
  exact ⟨e ⟨y,h⟩,by simpa using hy⟩

private theorem pack_area [CompactSpace X] (q : QuadraticDifferential P) (B : Cylinder P) {r : ℂ → ℝ}
    (eq : ∀ z ∈ strip B.h, ∀ e : Coordinate X, B.g z ∈ e.val.source →
      r z = ‖q.coeff e (e.val (B.g z))‖ * ‖deriv (e.val ∘ B.g) z‖^2) :
    IntegrableOn r (flatRect B) ∧ (∫ z in flatRect B, r z) ≤ q.area B.region := by
  obtain ⟨n,a,cov⟩ := finite_atlas (X := X)
  obtain ⟨int,t,ht,dis,val⟩ := pack a q (fun z _ => cov (B.g z)) (rect_meas B)
    (fun _ hz => B.hol.mdifferentiableAt ((strip_open B).mem_nhds hz.1)) (rect_inj B)
    (fun z h => eq z h.1)
  refine ⟨int,le_csSup ?_ ⟨n,a,t,fun i => ⟨(ht i).1,(ht i).2.1,
    (ht i).2.2.trans (image_mono (fun _ h => h.1))⟩,dis,val⟩⟩
  refine ⟨∑ i, ∫ z in (a i).val.target, ‖q.coeff (a i) z‖,?_⟩
  rintro _ ⟨m,e,s,h,j,rfl⟩
  exact pack_bound a cov q e s (fun i => (h i).1) (fun i => (h i).2.1) j


private theorem measurable_piece {D : Set ℂ} {f : ℂ → ℝ} (op : IsOpen D) (cf : ContinuousOn f D) :
    Measurable (D.indicator f) := by
  apply measurable_of_isOpen
  intro U u
  have m := (cf.isOpen_inter_preimage op u).measurableSet
  by_cases h : (0 : ℝ) ∈ U
  · rw [show D.indicator f ⁻¹' U = (D ∩ f ⁻¹' U) ∪ Dᶜ by
       ext z
       by_cases hz : z ∈ D <;> simp [hz,h]]
    exact m.union op.measurableSet.compl
  rw [show D.indicator f ⁻¹' U = D ∩ f ⁻¹' U by
       ext z
       by_cases hz : z ∈ D <;> simp [hz,h]]
  exact m

private def dens (q : QuadraticDifferential P) (B : Cylinder P) (e : Coordinate X) (z : ℂ) :=
  ‖q.coeff e (e.val (B.g z))‖ * ‖deriv (e.val ∘ B.g) z‖^2

private theorem dens_eq (q : QuadraticDifferential P) (B : Cylinder P) (e f : Coordinate X)
    {z : ℂ} (hz : z ∈ strip B.h) (he : B.g z ∈ e.val.source) (hf : B.g z ∈ f.val.source) :
    dens q B e z = dens q B f z := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  have g := B.hol.mdifferentiableAt ((strip_open B).mem_nhds hz)
  have d := chart_deriv g e he
  have t := chart_deriv
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) e.property (e.val.map_source he)) f
    (by rwa [e.val.left_inv he])
  have eq : (f.val ∘ B.g) =ᶠ[𝓝 z] (f.val ∘ e.val.symm) ∘ (e.val ∘ B.g) := by
    filter_upwards [g.continuousAt (e.val.open_source.mem_nhds he)] with w hw
    exact congrArg f.val (e.val.left_inv hw).symm
  unfold dens
  rw [eq.deriv_eq,deriv_comp z t d,q.overlap e f _ he hf (B.avoids z hz),norm_mul,norm_pow,norm_mul,mul_pow]
  rw [mul_assoc]; rfl

private theorem dens_cont (q : QuadraticDifferential P) (B : Cylinder P) (e : Coordinate X)
    {z : ℂ} (hz : z ∈ strip B.h) (he : B.g z ∈ e.val.source) :
    ContinuousAt (dens q B e) z := by
  have g := B.hol.mdifferentiableAt ((strip_open B).mem_nhds hz)
  have a : AnalyticAt ℂ (e.val ∘ B.g) z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(strip_open B).mem_nhds hz,g.continuousAt (e.val.open_source.mem_nhds he)] with w hw h
    exact chart_deriv (B.hol.mdifferentiableAt ((strip_open B).mem_nhds hw)) e h
  have c := q.analytic e _ (e.val.map_source he) (by rw [e.val.left_inv he]; exact B.avoids z hz)
  exact (c.continuousAt.comp_of_eq a.continuousAt rfl).norm.mul (a.deriv.continuousAt.norm.pow 2)

private theorem chart_density (q : QuadraticDifferential P) (B : Cylinder P) :
    ∃ ρ : ℂ → ℝ, Measurable ρ ∧ (∀ z, 0 ≤ ρ z) ∧
      ∀ z ∈ strip B.h, ∀ e : Coordinate X, B.g z ∈ e.val.source → (ρ z)^2 = dens q B e z := by
  let a (z : ℂ) : Coordinate X := ⟨chartAt ℂ (B.g z),chart_mem_atlas _ _⟩
  have src (z) : B.g z ∈ (a z).val.source := mem_chart_source _ _
  let h (z : ℂ) := dens q B (a z) z
  have c : ContinuousOn h (strip B.h) := by
    apply (strip_open B).continuousOn_iff.mpr
    intro z hz
    apply (dens_cont q B (a z) hz (src z)).congr
    have g := B.hol.continuousOn.continuousAt ((strip_open B).mem_nhds hz)
    filter_upwards [(strip_open B).mem_nhds hz,g ((a z).val.open_source.mem_nhds (src z))] with w hw e
    exact dens_eq q B (a z) (a w) hw e (src w)
  refine ⟨fun z => Real.sqrt ((strip B.h).indicator h z),
    Real.continuous_sqrt.measurable.comp (measurable_piece (strip_open B) c),
    fun _ => Real.sqrt_nonneg _,?_⟩
  intro z hz e he
  dsimp only
  rw [indicator_of_mem hz,show h z = dens q B e z from dens_eq q B _ _ hz (src z) he]
  exact Real.sq_sqrt (mul_nonneg (norm_nonneg _) (sq_nonneg _))


open SphereQuadratic in
private theorem poly_area {P : Set Y} (hp : P.Finite) (q : SphereQuadratic.Q P) (B : Surface.FiniteType.Cylinder P) :
    ∃ ρ : ℂ → ℝ, Measurable ρ ∧ (∀ z, 0 ≤ ρ z) ∧ Presentation.polynomial.IsDensity q B ρ ∧
      IntegrableOn (fun z => (ρ z)^2) (flatRect B) ∧
      (∫ z in flatRect B, (ρ z)^2) ≤ Presentation.polynomial.area q B.region := by
  let U := strip B.h ∩ B.g ⁻¹' south.source
  have op : IsOpen U := B.hol.continuousOn.isOpen_inter_preimage (strip_open B) south.open_source
  let f := south ∘ B.g
  have mem {z : ℂ} (hz : z ∈ strip B.h) (hn : B.g z ≠ OnePoint.infty) : z ∈ U :=
    ⟨hz,by change B.g z ∈ south.source; rwa [south_source]⟩
  have back {z : ℂ} (hz : z ∈ U) : (f z : Y) = B.g z := south.left_inv hz.2
  have an (z) (hz : z ∈ U) : AnalyticAt ℂ f z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [op.mem_nhds hz] with w hw
    have h := ((inCharts (f := B.g) (p := w) (q := ((0 : ℂ) : Y))
      (mem_chart_source ℂ w) (by rw [chart_coe]; exact hw.2)).mp
        (B.hol.mdifferentiableAt ((strip_open B).mem_nhds hw.1))).2
    rw [chart_coe] at h
    exact h
  let r (z : ℂ) := ‖coeff q (f z)‖ * ‖deriv f z‖^2
  have c : ContinuousOn r U := by
    apply op.continuousOn_iff.mpr
    intro z hz
    have no : f z ∉ nodes hp := by rw [mem_nodes hp,back hz]; exact B.avoids z hz.1
    have d : ContinuousAt (coeff q) (f z) := by
      simp_rw [show coeff q = (fun w => q.val.eval w / ∏ a ∈ nodes hp, (w - a)) from
        funext (coeff_nodes hp q)]
      exact q.val.continuous.continuousAt.div (by fun_prop)
        (Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun e => no (e.symm ▸ ha))
    exact (d.comp (an z hz).continuousAt).norm.mul ((an z hz).deriv.continuousAt.norm.pow 2)
  let ρ (z) := Real.sqrt (U.indicator r z)
  have e (z) (hz : z ∈ U) : (ρ z)^2 = r z := by
    unfold ρ
    rw [indicator_of_mem hz]
    exact Real.sq_sqrt (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  refine ⟨ρ,Real.continuous_sqrt.measurable.comp (measurable_piece op c),fun _ => Real.sqrt_nonneg _,
    fun z hz hn => e z (mem hz hn),?_⟩
  let s := flatRect B ∩ U
  have ms : MeasurableSet s := (rect_meas B).inter op.measurableSet
  have a : flatRect B =ᵐ[volume] s := by
    have sub : (flatRect B ∩ B.g ⁻¹' {OnePoint.infty}).Subsingleton := fun _ hx _ hy =>
      rect_inj B hx.1 hy.1 ((show B.g _ = OnePoint.infty from hx.2).trans (show B.g _ = OnePoint.infty from hy.2).symm)
    have ev : ∀ᵐ z : ℂ, z ∉ flatRect B ∩ B.g ⁻¹' {OnePoint.infty} :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using sub.measure_zero volume)
    filter_upwards [ev] with z hz
    exact ⟨fun h => ⟨h,mem h.1 fun bad => hz ⟨h,bad⟩⟩,fun h => h.1⟩
  have j : InjOn f s := south.injOn.comp ((rect_inj B).mono inter_subset_left) (fun _ h => h.2.2)
  have i := External.simple_poles_integrable hp q
  have b := change_area (r := fun z => (ρ z)^2) (t := fun w => ‖coeff q w‖) ms
    (fun z h => (an z h.2).differentiableAt) j (fun z h => e z h.2) i.integrableOn
  rw [integrableOn_congr_set_ae a,setIntegral_congr_set a]
  refine ⟨b.1,b.2.trans_le ?_⟩
  apply setIntegral_mono_set i.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
  apply Eventually.of_forall
  rintro _ ⟨z,h,rfl⟩
  exact ⟨z,h.1.1,(back h.2).symm⟩

/-- The area recorded by either presentation dominates the area over an
open period rectangle of the pullback. -/
theorem flat_area [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    (M : Presentation X) (hp : P.Finite) (q : M.Form P) (B : Cylinder P) :
    ∃ ρ : ℂ → ℝ, Measurable ρ ∧ (∀ z, 0 ≤ ρ z) ∧ M.IsDensity q B ρ ∧
      IntegrableOn (fun z => (ρ z)^2) (flatRect B) ∧
      (∫ z in flatRect B, (ρ z)^2) ≤ M.area q B.region := by
  cases M with
  | charts X =>
    obtain ⟨ρ,m,l,e⟩ := chart_density q B
    exact ⟨ρ,m,l,e,pack_area q B (r := fun z => (ρ z)^2) e⟩
  | polynomial => exact poly_area hp q B

end RiemannSurface.Flat
end

