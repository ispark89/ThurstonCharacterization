/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PackedPhase
@[expose] public section
open Set Filter MeasureTheory Topology Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner.PreferredPacking
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

-- The disjoint chart partition from Hubbard.SourceArea in preferred coordinates.
private theorem measurable_local_preimage {Y : Type} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {D : Set ℂ} {g : ℂ → Y} {V : Set Y}
    (cg : ContinuousOn g D) (md : MeasurableSet D) (mv : MeasurableSet V) :
    MeasurableSet (g ⁻¹' V ∩ D) := by
  classical
  let G := D.piecewise g (fun _ => g 0)
  have m : Measurable G := cg.measurable_piecewise continuousOn_const md
  have eq : g ⁻¹' V ∩ D = G ⁻¹' V ∩ D := by
    ext z
    by_cases h : z ∈ D <;> simp [G,h]
  rw [eq]
  exact (mv.preimage m).inter md
theorem exists_cover [CompactSpace X] : ∃ A : PreferredPacking X, A.Covers := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let U := (univ : Set X)
  have mu : MeasurableSet U := MeasurableSet.univ
  classical
  obtain ⟨F,_,sub⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => (chartAt ℂ x).source)
    (fun x _ => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ x))
  let n := Fintype.card ↥F
  let e := Fintype.equivFin ↥F
  let a : Fin n → Coordinate X := fun i =>
    ⟨chartAt ℂ (e.symm i).val,chart_mem_atlas _ _⟩
  let W (i : Fin n) := U ∩ (a i).val.source
  let V := disjointed W
  have vu (i) : V i ⊆ U := (disjointed_subset W i).trans inter_subset_left
  have vi (i) : V i ⊆ (a i).val.source := (disjointed_subset W i).trans inter_subset_right
  have mw (i) : MeasurableSet (W i) := mu.inter (a i).val.open_source.measurableSet
  have mv (i) : MeasurableSet (V i) := by
    rw [show V = disjointed W from rfl,disjointed_apply,Finset.sup_eq_iSup]
    exact (mw i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => mw j)
  have cover : (⋃ i, V i) = U := by
    refine Subset.antisymm (iUnion_subset vu) ?_
    rw [show V = disjointed W from rfl,iUnion_disjointed]
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (sub (mem_univ x))
    exact mem_iUnion.mpr ⟨e ⟨y,hy⟩,hx,by simpa [a] using hxy⟩
  let s (i : Fin n) := (a i).val.symm ⁻¹' V i ∩ (a i).val.target
  have ms (i) : MeasurableSet (s i) := measurable_local_preimage
    (a i).val.continuousOn_symm (a i).val.open_target.measurableSet (mv i)
  have eq (i) : (a i).val.symm '' s i = V i := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hz => hz.1) ?_
    intro x hx
    have src := vi i hx
    refine ⟨(a i).val x,⟨?_,(a i).val.map_source src⟩,(a i).val.left_inv src⟩
    exact (show (a i).val.symm ((a i).val x) ∈ V i by rw [(a i).val.left_inv src]; exact hx)
  let A : PreferredPacking X := ⟨n,fun i => (e.symm i).val,s,ms,fun _ => inter_subset_right,
    fun i j ne => by
      change Disjoint ((a i).val.symm '' s i) ((a j).val.symm '' s j)
      rw [eq,eq]
      exact disjoint_disjointed W ne⟩
  refine ⟨A,fun x => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, V i by rw [cover]; trivial)
  refine ⟨i,vi i hi,?_,(a i).val.map_source (vi i hi)⟩
  change (a i).val.symm ((a i).val x) ∈ V i
  rwa [(a i).val.left_inv (vi i hi)]

-- Refine the change-of-variables argument of FlatArea to measurable pieces.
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

private theorem pack {n : ℕ} (a : Fin n → Coordinate X) (B : Fin n → Set ℂ) (mb : ∀ i, MeasurableSet (B i)) (ib : ∀ i, B i ⊆ (a i).val.target)
    (q : QuadraticDifferential P) {s : Set ℂ} {g : ℂ → X} {r : ℂ → ℝ}
    (cover : ∀ z ∈ s, ∃ i, g z ∈ (a i).val.source ∧ (a i).val (g z) ∈ B i) (ms : MeasurableSet s) (dg : ∀ z ∈ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (j : InjOn g s) (eq : ∀ z ∈ s, ∀ e : Coordinate X, g z ∈ e.val.source →
      r z = ‖q.coeff e (e.val (g z))‖ * ‖deriv (e.val ∘ g) z‖^2) :
    IntegrableOn r s ∧ ∃ t : Fin n → Set ℂ,
      (∀ i, MeasurableSet (t i) ∧ t i ⊆ B i ∧ (a i).val.symm '' t i ⊆ g '' s) ∧
      (∀ i k, i ≠ k → Disjoint ((a i).val.symm '' t i) ((a k).val.symm '' t k)) ∧
      (∫ z in s, r z) = ∑ i, ∫ w in t i, ‖q.coeff (a i) w‖ := by
  let U (i : Fin n) := ((a i).val ∘ g) ⁻¹' B i ∩ (s ∩ interior (g ⁻¹' (a i).val.source))
  let V := disjointed U
  have sub (i) : V i ⊆ U i := disjointed_subset U i
  have ss (i) : V i ⊆ s := (sub i).trans (inter_subset_right.trans inter_subset_left)
  have src (i) {z} (h : z ∈ V i) : g z ∈ (a i).val.source := (show z ∈ g ⁻¹' (a i).val.source from interior_subset (sub i h).2.2)
  have mu (i) : MeasurableSet (U i) := by
    apply measurable_local_preimage _ (ms.inter isOpen_interior.measurableSet) (mb i)
    exact fun z hz => (chart_deriv (dg z hz.1) (a i) (show z ∈ g ⁻¹' (a i).val.source from interior_subset hz.2)).continuousAt.continuousWithinAt
  have m (i) : MeasurableSet (V i) := by
    unfold V
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (mu i).diff (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => mu l)
  have cov : (⋃ i, V i) = s := by
    refine Subset.antisymm (iUnion_subset ss) ?_
    rw [show (⋃ i, V i) = ⋃ i, U i from iUnion_disjointed]
    intro z hz
    obtain ⟨i,h⟩ := cover z hz
    exact mem_iUnion.mpr ⟨i,h.2,hz,mem_interior_iff_mem_nhds.mpr
      ((dg z hz).continuousAt ((a i).val.open_source.mem_nhds h.1))⟩
  let f (i : Fin n) := (a i).val ∘ g
  let t (i) := f i '' V i
  have tgt (i) : t i ⊆ B i := image_subset_iff.mpr fun _ h => (sub i h).1
  have di (i) (z) (hz : z ∈ V i) : DifferentiableAt ℂ (f i) z :=
    chart_deriv (dg z (ss i hz)) _ (src i hz)
  have ji (i) : InjOn (f i) (V i) := (a i).val.injOn.comp (j.mono (ss i)) (fun _ h => src i h)
  have im (i) : (a i).val.symm '' t i = g '' V i := by
    unfold t
    rw [image_image]
    exact Set.image_congr fun _ h => (a i).val.left_inv (src i h)
  have val (i) := change_area (r := r) (m i) (di i) (ji i) (t := fun w => ‖q.coeff (a i) w‖)
    (fun z hz => eq z (ss i hz) _ (src i hz)) ((q.integrable _).mono_set ((tgt i).trans (ib i)))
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


theorem pack_bound {n : ℕ} (a : Fin n → Coordinate X) (B : Fin n → Set ℂ) (mb : ∀ i, MeasurableSet (B i)) (ib : ∀ i, B i ⊆ (a i).val.target) (cover : ∀ x : X, ∃ i, x ∈ (a i).val.source ∧ (a i).val x ∈ B i)
    (q : QuadraticDifferential P) {m : ℕ} (e : Fin m → Coordinate X) (s : Fin m → Set ℂ)
    (ms : ∀ j, MeasurableSet (s j)) (inc : ∀ j, s j ⊆ (e j).val.target)
    (dis : ∀ i k, i ≠ k → Disjoint ((e i).val.symm '' s i) ((e k).val.symm '' s k)) :
    (∑ j, ∫ z in s j, ‖q.coeff (e j) z‖) ≤ ∑ i, ∫ z in B i, ‖q.coeff (a i) z‖ := by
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
  choose t ht _ eqt using fun j => (pack a B mb ib q (fun z _ => cover ((e j).val.symm z)) (ms j)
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
    (fun j => (q.integrable (a i)).mono_set ((ht j i).2.1.trans (ib i)))]
  exact setIntegral_mono_set ((q.integrable (a i)).mono_set (ib i)) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (fun _ h => iUnion_subset (fun j => (ht j i).2.1) h))

theorem totalMass_eq_area (A : PreferredPacking X) (cover : A.Covers)
    (q : QuadraticDifferential P) : A.totalMass q = q.area univ := by
  symm
  unfold QuadraticDifferential.area
  apply IsGreatest.csSup_eq
  refine ⟨⟨A.n,A.coord,A.piece,fun i => ⟨A.measurable i,A.inside i,subset_univ _⟩,
    A.disjoint,rfl⟩,?_⟩
  rintro _ ⟨m,e,s,hs,dis,rfl⟩
  exact pack_bound A.coord A.piece A.measurable A.inside cover q e s
    (fun i => (hs i).1) (fun i => (hs i).2.1) dis

end Teichmuller.Gardiner.PreferredPacking
end
