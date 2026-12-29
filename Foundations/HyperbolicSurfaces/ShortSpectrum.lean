/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Pants.Pants
public import Foundations.HyperbolicSurfaces.Mumford
public import Foundations.HyperbolicSurfaces.Systole

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-! # DH §7.3. Short curves and compactness. -/
open Surface Thurston Set
open scoped Manifold ContDiff
open Surface.Collar
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic
/-- The collar and straightening input needed to enumerate a nonempty
family of sufficiently short simple classes. -/
theorem sphere_short_representatives (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) (x : TeichmullerSpace S P)
    (U : Set ℝ) (short : U ⊆ Ioi cutoff)
    (ne : (spectrumW x ∩ U).Nonempty) :
    ∃ (n : ℕ) (Γ : Multicurve P n),
      (∀ i, logWeight x (Γ.curve i) ∈ U) ∧
      ∀ C, EssentialCurve P C → logWeight x C ∈ U → ∃ i, CurveIsotopic P C (Γ.curve i) := by
  classical
  obtain ⟨A⟩ := geodesic_model sphere fin hp x
  -- Work with classes rather than distinct length values.
  let E := {C : Set S // EssentialCurve P C ∧ logWeight x C ∈ U}
  let r : Setoid E :=
    { r := fun C D => CurveIsotopic P C.val D.val
      iseqv := ⟨fun _ => CurveIsotopic.refl _ _, fun h => CurveIsotopic.symm h,
        fun h k => CurveIsotopic.trans h k⟩ }
  let I := Quotient r
  have ni : Nonempty I := by
    obtain ⟨_, ⟨C, hc, rfl⟩, hu⟩ := ne
    exact ⟨Quotient.mk r ⟨C, hc, hu⟩⟩
  have data (i : I) : ∃ g : ClosedGeodesic A.cover, g.Simple ∧
      CurveIsotopic P i.out.val (A.curve g) :=
    A.straightens _ i.out.property.1
  let g : I → ClosedGeodesic A.cover := fun i => (data i).choose
  have simple (i : I) : (g i).Simple := (data i).choose_spec.1
  have iso (i : I) : CurveIsotopic P i.out.val (A.curve (g i)) := (data i).choose_spec.2
  have member (i : I) : logWeight x (A.curve (g i)) ∈ U := by
    rw [← isotopic_weight (iso i) x]
    exact i.out.property.2
  have small (i : I) : (g i).length < shortLimit := by
    have h : cutoff < logWeight x (A.curve (g i)) := short (member i)
    have len : geodesicLength x (A.curve (g i)) = (g i).length :=
      (A.realizes _ (simple i)).2
    rw [cutoff, logWeight, len, neg_lt_neg_iff] at h
    exact (Real.log_lt_log_iff (g i).pos shortLimit_pos).mp h
  have distinct (i j : I) (ne : i ≠ j) :
      ¬ CurveIsotopic P (A.curve (g i)) (A.curve (g j)) := by
    intro h
    have out : Quotient.mk r i.out = Quotient.mk r j.out :=
      Quotient.sound ((iso i).trans (h.trans (iso j).symm))
    exact ne (i.out_eq.symm.trans (out.trans j.out_eq))
  have dis (i j : I) (ne : i ≠ j) : Disjoint (A.curve (g i)) (A.curve (g j)) := by
    have width := proposition_6_1_b (show (g i).length ∈ Ioi 0 from (g i).pos)
      (show shortLimit ∈ Ioi 0 from shortLimit_pos) (small i)
    rcases HyperbolicSurface.corollary_6_5 (g i) (g j) (simple i) (simple j)
        (by linarith [small j, shortLimit_eta]) with heq | hd
    · apply False.elim
      apply distinct i j ne
      unfold GeodesicModel.curve
      rw [heq]
      exact CurveIsotopic.refl _ _
    · exact Set.disjoint_image_of_injective (Subtype.val_injective.comp A.mark.injective) hd
  -- Every finite subfamily is a multicurve. The pants bound then also
  -- bounds the *whole* family, without assuming a finite short spectrum.
  let family (n : ℕ) (hn : 0 < n) (e : Fin n ↪ I) : Multicurve P n :=
    { nonempty := hn
      curve := fun i => A.curve (g (e i))
      essential := fun i => (A.realizes _ (simple (e i))).1
      disjoint := fun i j h => dis _ _ (e.injective.ne h)
      distinct := fun i j h => distinct _ _ (e.injective.ne h) }
  have fi : Finite I := by
    by_contra h
    let := not_finite_iff_infinite.mp h
    have impossible := Pants.count_of_model sphere fin A
      (family (P.ncard + 1) (Nat.succ_pos _) (Fin.valEmbedding.trans (Infinite.natEmbedding I)))
    omega
  let := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  refine ⟨_, family _ (Fintype.card_pos_iff.mpr ni) e.toEmbedding,
    fun i => member (e i), ?_⟩
  intro C hC hU
  let c : E := ⟨C, hC, hU⟩
  obtain ⟨i, hi⟩ := e.surjective (Quotient.mk r c)
  have same : CurveIsotopic P C (e i).out.val :=
    Quotient.exact (s := r) (hi.symm.trans (e i).out_eq.symm)
  exact ⟨i, same.trans (iso (e i))⟩

theorem sphere_short_count (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) (x : TeichmullerSpace S P) :
    (spectrumW x ∩ Ioi cutoff).Finite ∧
      (spectrumW x ∩ Ioi cutoff).ncard ≤ P.ncard - 3 := by
  rcases (spectrumW x ∩ Ioi cutoff).eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨n, Γ, _, cover⟩ := sphere_short_representatives sphere fin hp x _ (Subset.refl _) h
  let v := fun i => logWeight x (Γ.curve i)
  have sub : spectrumW x ∩ Ioi cutoff ⊆ v '' (univ : Set (Fin n)) := by
    rintro _ ⟨⟨C, hc, rfl⟩, lt⟩
    obtain ⟨i, hi⟩ := cover C hc lt
    exact ⟨i, mem_univ _, (isotopic_weight hi x).symm⟩
  have hf := (finite_univ (α := Fin n)).image v
  refine ⟨hf.subset sub, (ncard_le_ncard sub hf).trans ((ncard_image_le (finite_univ (α := Fin n))).trans ?_)⟩
  simpa using External.pants_bound sphere fin Γ

namespace FiniteType

def spectrumW (x : TeichmullerSpace S P) : Set ℝ :=
  {w | ∃ C, Essential P C ∧ logWeight x C = w}

def W (x : TeichmullerSpace S P) : ℝ := sSup (spectrumW x)

theorem spectrum_sphere (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) (x : TeichmullerSpace S P) :
    spectrumW x = Surface.spectrumW x := by
  simp only [spectrumW,Surface.spectrumW,essential_sphere sphere]

theorem W_sphere (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) (x : TeichmullerSpace S P) :
    W x = Surface.W x := congrArg sSup (spectrum_sphere sphere x)

variable [CompactSpace S]

theorem bounded_spectrum [HasStraightening S] (fin : P.Finite) (neg : Negative S P) (x : TeichmullerSpace S P) :
    BddAbove (spectrumW x) := by
  obtain ⟨ε,pos,le⟩ := systole fin neg x
  refine ⟨-Real.log ε, ?_⟩
  rintro _ ⟨C,hc,rfl⟩
  exact neg_le_neg (Real.log_le_log pos (le C hc))

theorem weight_le_W [HasStraightening S] (fin : P.Finite) (neg : Negative S P) {C : Set S} (hc : Essential P C)
    (x : TeichmullerSpace S P) : logWeight x C ≤ W x :=
  le_csSup (bounded_spectrum fin neg x) ⟨C,hc,rfl⟩

/-- The log systole is 2-Lipschitz in every genus. -/
theorem proposition_7_3_a [HasStraightening S] (fin : P.Finite) (neg : Negative S P) (x y : TeichmullerSpace S P) :
    |W x - W y| ≤ 2 * distance x y := by
  by_cases h : ∃ C, Essential P C
  · obtain ⟨C, hc⟩ := h
    have hn (z : TeichmullerSpace S P) : (spectrumW z).Nonempty := ⟨_, C, hc, rfl⟩
    apply abs_sub_le_iff.mpr
    constructor
    · apply sub_le_iff_le_add.mpr
      apply csSup_le (hn x)
      rintro _ ⟨D, hd, rfl⟩
      have h₁ := (abs_sub_le_iff.mp (log_length_bound fin neg hd x y)).1
      have h₂ := weight_le_W fin neg hd y
      linarith
    · apply sub_le_iff_le_add.mpr
      apply csSup_le (hn y)
      rintro _ ⟨D, hd, rfl⟩
      have h₁ := (abs_sub_le_iff.mp (log_length_bound fin neg hd x y)).2
      have h₂ := weight_le_W fin neg hd x
      linarith
  · have e (z : TeichmullerSpace S P) : spectrumW z = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨C, hc, _⟩ => h ⟨C, hc⟩
    let := Surface.FiniteType.metric fin neg.hasFiniteType
    simp only [W,e,sub_self,abs_zero,← Surface.FiniteType.metric_dist fin neg.hasFiniteType]
    exact mul_nonneg (by norm_num) dist_nonneg

end FiniteType

theorem External.bounded_spectrum (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) (x : TeichmullerSpace S P) :
    BddAbove (spectrumW x) := by
  let := HasStraightening.of_sphere sphere
  let := sphere.some.symm.compactSpace
  rw [← Surface.FiniteType.spectrum_sphere sphere]
  exact Surface.FiniteType.bounded_spectrum fin (Or.inl ⟨sphere,hp⟩) x

theorem weight_le_W (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) {C : Set S} (hc : EssentialCurve P C)
    (x : TeichmullerSpace S P) : logWeight x C ≤ W x :=
  le_csSup (External.bounded_spectrum sphere fin hp x) ⟨C, hc, rfl⟩

/-- Proposition 7.3(a). For the empty simple spectrum the two suprema agree. -/
theorem proposition_7_3_a (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) (x y : TeichmullerSpace S P) :
    |W x - W y| ≤ 2 * extremalDistance x y := by
  let := HasStraightening.of_sphere sphere
  let := sphere.some.symm.compactSpace
  rw [← Surface.FiniteType.W_sphere sphere,← Surface.FiniteType.W_sphere sphere,← Surface.FiniteType.distance_sphere sphere]
  exact Surface.FiniteType.proposition_7_3_a fin (Or.inl ⟨sphere,hp⟩) x y

section Compactness
variable [m : MetricSpace (TeichmullerSpace S P)]
attribute [local instance] instTopologicalSpaceQuotTeichmullerSpaceLabelRel

namespace FiniteType

/-- The compactness statement follows in any genus from compactness of
the corresponding thick part of the labeled moduli space. -/
theorem proposition_7_3_b_of_thick [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Negative S P)
    (M : ℝ) (thick : ∃ K : Set (Quot (LabelRel P)), IsCompact K ∧ ∀ x : TeichmullerSpace S P,
      Quot.mk (LabelRel P) x ∈ K ↔ ∀ C, Essential P C → Real.exp (-M) ≤ geodesicLength x C) :
    ∃ K : Set (Quot (LabelRel P)), IsCompact K ∧ ∀ x : TeichmullerSpace S P,
      W x ≤ M ↔ Quot.mk (LabelRel P) x ∈ K := by
  obtain ⟨K, compact, hK⟩ := thick
  by_cases h : ∃ C, Essential P C
  · obtain ⟨C, hc⟩ := h
    refine ⟨K, compact, fun x => ?_⟩
    rw [hK]
    have aux (D : Set S) (hd : Essential P D) :
        logWeight x D ≤ M ↔ Real.exp (-M) ≤ geodesicLength x D := by
      obtain ⟨γ, _, _, _, len⟩ := simple_class_length fin neg hd
      have pos := (len x).1
      rw [(len x).2] at pos
      rw [← Real.le_log_iff_exp_le pos, logWeight]
      constructor <;> intro a <;> linarith
    constructor
    · exact fun t D hd => (aux D hd).mp ((weight_le_W fin neg hd x).trans t)
    · intro t
      apply csSup_le (show (spectrumW x).Nonempty from ⟨_, C, hc, rfl⟩)
      rintro _ ⟨D, hd, rfl⟩
      exact (aux D hd).mpr (t D hd)
  · have e (z : TeichmullerSpace S P) : spectrumW z = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨C, hc, _⟩ => h ⟨C, hc⟩
    by_cases a : sSup (∅ : Set ℝ) ≤ M
    · exact ⟨K, compact, fun x => iff_of_true (by rwa [W, e])
        ((hK x).mpr fun D hd => (h ⟨D, hd⟩).elim)⟩
    · exact ⟨∅, isCompact_empty, fun x => iff_of_false (by rwa [W, e]) (notMem_empty _)⟩

end FiniteType

/-- Proposition 7.3(b), in the topology coinduced by the marked quotient. -/
theorem proposition_7_3_b (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard)
    (metric : ∀ x y : TeichmullerSpace S P, dist x y = extremalDistance x y)
    (M : ℝ) :
    ∃ K : Set (Quot (LabelRel P)), IsCompact K ∧ ∀ x : TeichmullerSpace S P,
      W x ≤ M ↔ Quot.mk (LabelRel P) x ∈ K := by
  let := HasStraightening.of_sphere sphere
  let := sphere.some.symm.compactSpace
  have thick := External.mumford sphere fin hp metric _ (Real.exp_pos (-M))
  simp only [← Surface.FiniteType.essential_sphere sphere] at thick
  simpa only [Surface.FiniteType.W_sphere sphere] using
    Surface.FiniteType.proposition_7_3_b_of_thick fin (Or.inl ⟨sphere,hp⟩) M thick
end Compactness

end Surface
